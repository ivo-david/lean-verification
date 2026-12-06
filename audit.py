"""Fresh source rebuild and enforced axiom audit, using only this project's dependencies.

Usage: python audit.py [--negative-test] [--output-dir PATH]
Requires the pinned Lean compiler and the dependencies listed in lake-manifest.json.
Every run has a new output directory; pre-existing project oleans cannot satisfy it.
Every module is compiled with `-E hasSorry`, so an admission anywhere fails the run.
The scanner's module list and proved-claim list are cross-checked against the sources,
and the audit inputs (driver, lakefile, manifest, toolchain, paper) are hashed into results.json.
With --negative-test, five deliberately broken variants must each be rejected.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
# Flags for every audited compile. `-E hasSorry` turns `declaration uses sorry` into an error,
# so an admission anywhere (library, Audit.lean, AuditStrict.lean) fails the run.
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-E", "hasSorry"]
# Inputs pinned together with the result.
PINNED_INPUTS = ["audit.py", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "SOURCE.md", "CLAIMS.md", "reference/paper-source.txt"]
PAPER_SHA256 = "d71834743d9381934aee16cf919d4b8616e6d64735c91c26e01d89eff82750a8"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-test", action="store_true",
                        help="also confirm that the gate rejects a deliberately admitted theorem")
    parser.add_argument("--output-dir", type=Path, default=ROOT / ".audit",
                        help="parent directory for the new audit run")
    args = parser.parse_args()
    pin = (ROOT / "lean-toolchain").read_text().strip()
    candidate = Path.home() / ".elan/toolchains" / pin.replace("/", "--").replace(":", "---") / "bin"
    lean = candidate / ("lean.exe" if os.name == "nt" else "lean")
    if not lean.is_file():
        found = shutil.which("lean")
        if not found:
            raise RuntimeError(f"Install the toolchain in lean-toolchain first: {pin}")
        lean = Path(found)
    version = subprocess.check_output([str(lean), "--version"], cwd=ROOT, text=True).strip()
    expected_version = pin.rsplit(":v", 1)[-1]
    if f"version {expected_version}," not in version:
        raise RuntimeError(f"Wrong compiler: {version}; expected {pin}")
    run = args.output_dir.resolve() / datetime.datetime.now(datetime.timezone.utc).strftime("run-%Y%m%dT%H%M%S%fZ")
    build = run / "lib/lean"
    build.mkdir(parents=True)
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    deps = []
    provenance = []
    for package in lock["packages"]:
        directory = ROOT / ".lake/packages" / package["name"]
        artifacts = directory / ".lake/build/lib/lean"
        if not directory.is_dir() or (package["name"] == "mathlib" and not (artifacts / "Mathlib.olean").is_file()):
            raise RuntimeError(f"Missing dependency/cache {directory}. Run 'lake exe cache get' first.")
        revision = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        status = subprocess.check_output(["git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"], text=True)
        if revision != package["rev"] or status:
            raise RuntimeError(f"Dependency differs from its lock: {package['name']} ({revision})\n{status}")
        provenance.append({"name": package["name"], "revision": revision, "tracked_files_clean": True,
                           "compiled_cache_present": artifacts.is_dir()})
        deps.append(artifacts)
    env = os.environ.copy()
    # Deliberately omit .lake/build/lib/lean: old project artifacts must not be imported.
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *deps]))
    sources = {"NgonsOnCube": ROOT / "NgonsOnCube.lean"}
    sources.update({".".join(p.relative_to(ROOT).with_suffix("").parts): p
                    for p in (ROOT / "NgonsOnCube").rglob("*.lean")})
    sources.update({"Audit": ROOT / "Audit.lean", "AuditStrict": ROOT / "AuditStrict.lean"})
    order, seen = [], set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for imp in re.findall(r"^import\s+(\S+)", sources[name].read_text(encoding="utf-8"), re.M):
            if imp.startswith("NgonsOnCube") or imp in ("Audit", "AuditStrict"):
                if imp not in sources:
                    raise RuntimeError(f"Missing local module {imp}")
                visit(imp)
        order.append(name)
    for name in ("NgonsOnCube", "Audit", "AuditStrict"):
        visit(name)
    hashes = {str(sources[name].relative_to(ROOT)): digest(sources[name]) for name in order}
    orphans = sorted(set(sources) - set(order))
    if orphans:
        raise RuntimeError(f"Source modules not imported by the audited roots: {orphans}")
    pinned = {path: digest(ROOT / path) for path in PINNED_INPUTS}
    if pinned["reference/paper-source.txt"] != PAPER_SHA256:
        raise RuntimeError("Paper source does not match the pinned SHA-256")
    report = {"compiler": version, "lean_flags": STRICT, "dependencies": provenance,
              "pinned_input_sha256": pinned, "source_sha256": hashes, "modules": []}
    def save():
        (run / "results.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    save()
    for name in order:
        output = build / Path(*name.split(".")).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = [str(lean), "-j", "2", *STRICT, "-o", str(output), str(sources[name])]
        print(f"Checking {name}...", flush=True)
        start = time.monotonic()
        logfile = run / f"{name}.log"
        with logfile.open("wb") as log:
            result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
        report["modules"].append({"module": name, "exit_code": result.returncode,
                                  "seconds": round(time.monotonic() - start, 2)})
        save()
        if result.returncode:
            print(logfile.read_text(encoding="utf-8", errors="replace")[-12000:])
            raise RuntimeError(f"Failed {name}; see {logfile}")
    strict_log = (run / "AuditStrict.log").read_text(encoding="utf-8")
    if "AUDIT PASS:" not in strict_log:
        raise RuntimeError("Strict audit returned without its success marker")
    # The scanner's module list must be exactly the audited library modules.
    scanned = set(re.findall(r"AUDIT_MODULE (\S+)", strict_log))
    library = {name for name in order if name not in ("Audit", "AuditStrict")}
    if scanned != library:
        raise RuntimeError(f"Scanned modules differ from audited sources: "
                           f"missing {sorted(library - scanned)}, extra {sorted(scanned - library)}")
    # Every `def Claim.X` in Statements.lean must be reported as proved by the scanner.
    stated = set(re.findall(r"^def Claim\.(\w+)", (ROOT / "NgonsOnCube/Statements.lean")
                            .read_text(encoding="utf-8"), re.M))
    proved = set(re.findall(r"AUDIT_CLAIM NgonsOnCube\.Claim\.(\w+) proved by", strict_log))
    if stated != proved:
        raise RuntimeError(f"Claims not proved: {sorted(stated - proved)}; "
                           f"unexpected: {sorted(proved - stated)}")
    report["claims_proved"] = sorted(proved)
    report["modules_scanned"] = sorted(scanned)
    if args.negative_test:
        body = (ROOT / "AuditStrict.lean").read_text(encoding="utf-8")
        body = body.replace("import NgonsOnCube\n", "import NgonsOnCube\n"
                            "theorem NgonsOnCube.auditCanary : False := by sorry\n", 1)
        canary = run / "NegativeAudit.lean"
        canary.write_text(body, encoding="utf-8")
        result = subprocess.run([str(lean), "-j", "2", str(canary)], cwd=run, env=env, capture_output=True)
        log = result.stdout + result.stderr
        (run / "negative-test.log").write_bytes(log)
        if result.returncode == 0 or b"AUDIT FAIL" not in log or b"sorryAx" not in log:
            raise RuntimeError("Negative test failed: admitted theorem was not rejected as expected")
        tests = {"admitted theorem before the scanner": "PASS"}
        def expect_failure(label, path, markers, extra_path=None, flags=STRICT):
            env2 = dict(env)
            if extra_path:
                # The canary library replaces the build directory: Lean resolves a package
                # from a single root, so the canaries must sit beside the audited modules.
                env2["LEAN_PATH"] = os.pathsep.join(map(str, [extra_path, *deps]))
            res = subprocess.run([str(lean), "-j", "2", *flags, str(path)], cwd=run, env=env2,
                                 capture_output=True)
            out = res.stdout + res.stderr
            (run / f"negative-{path.stem}.log").write_bytes(out)
            if res.returncode == 0 or not all(m in out for m in markers):
                raise RuntimeError(f"Negative test failed: {label}")
            tests[label] = "PASS"
        # An admitted theorem in an imported project module.
        canary_lib = run / "canary-lib"
        shutil.copytree(build, canary_lib)
        canary_src = run / "AuditImportedCanary.lean"
        canary_src.write_text("import NgonsOnCube\n"
                              "theorem NgonsOnCube.auditImportedCanary : False := by sorry\n",
                              encoding="utf-8")
        res = subprocess.run([str(lean), "-o", str(canary_lib / "NgonsOnCube/AuditImportedCanary.olean"),
                             str(canary_src)], cwd=run, env=env, capture_output=True)
        if res.returncode:
            raise RuntimeError("Could not build the imported canary module")
        clean = (ROOT / "AuditStrict.lean").read_text(encoding="utf-8")
        imported = run / "NegImported.lean"
        imported.write_text(clean.replace("import NgonsOnCube\n",
                            "import NgonsOnCube\nimport NgonsOnCube.AuditImportedCanary\n", 1),
                            encoding="utf-8")
        expect_failure("admitted theorem in an imported module", imported,
                       [b"AUDIT FAIL", b"sorryAx"], canary_lib, flags=[])
        # A claim without a proof, in an imported module.
        claim_src = run / "AuditClaimCanary.lean"
        claim_src.write_text("import NgonsOnCube\n"
                             "def NgonsOnCube.Claim.auditCanaryClaim : Prop := False\n",
                             encoding="utf-8")
        res = subprocess.run([str(lean), "-o", str(canary_lib / "NgonsOnCube/AuditClaimCanary.olean"),
                             str(claim_src)], cwd=run, env=env, capture_output=True)
        if res.returncode:
            raise RuntimeError("Could not build the claim canary module")
        unproved = run / "NegClaim.lean"
        unproved.write_text(clean.replace("import NgonsOnCube\n",
                            "import NgonsOnCube\nimport NgonsOnCube.AuditClaimCanary\n", 1),
                            encoding="utf-8")
        expect_failure("named claim without a theorem", unproved,
                       [b"AUDIT FAIL", b"auditCanaryClaim"], canary_lib, flags=[])
        # Admissions after the scanner and in Audit.lean, under the standard audit flags.
        after = run / "NegAfterScanner.lean"
        after.write_text(clean + "\nexample : False := by sorry\n", encoding="utf-8")
        expect_failure("admission after the scanner", after, [b"declaration uses `sorry`"])
        audit_copy = run / "NegAudit.lean"
        audit_copy.write_text((ROOT / "Audit.lean").read_text(encoding="utf-8")
                              + "\nexample : False := by sorry\n", encoding="utf-8")
        expect_failure("admission in Audit.lean", audit_copy, [b"declaration uses `sorry`"])
        report["negative_tests"] = tests
    drift = [path for path, sha in {**hashes, **pinned}.items() if digest(ROOT / path) != sha]
    if drift:
        raise RuntimeError(f"Sources changed during audit: {drift}")
    report["status"] = "PASS"
    save()
    print(f"PASS. Evidence: {run}", flush=True)
    return 0

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    try:
        sys.exit(main())
    except (RuntimeError, subprocess.CalledProcessError) as error:
        print(f"AUDIT FAILED: {error}", file=sys.stderr)
        sys.exit(1)
