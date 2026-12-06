# Lean verification of “How Many Different Regular n-gons Can Be Inscribed in a Cube?”

This repository contains the Lean formalization, locked dependencies, a manuscript reference, and instructions for reproducing the audit.

**Scope of the verification.** The library verifies the paper’s complete side-length and existence classifications and the supporting results marked as proved in the [claims ledger](CLAIMS.md). All 30 `Claim.*` propositions in `Statements.lean` have unconditional proofs that use only Lean's standard axioms. The library determines the exact side-length sets for every n = 3, …, 12, refining the counts in Table 1. In particular, `SideLengths 5 = (0, s_max]` with s_max = (√2 + √6 + √10 − √30)/2. The diagonal-width lemma behind the pentagon bound (`Claim.decagonWidth`) is proved by formalizing the paper's appendix argument (`NgonsOnCube/Width*.lean`), and its sharpness for the paper's explicit orientation is `Claim.decagonWidthSharp`. For n ≥ 3 the library also proves that an inscribed regular n-gon exists exactly when n ≤ 9 or n = 12.

The library proves the classification of whole regular cube sections and the geometric doubling procedure, including its exact image. It also proves the universal nonagon and heptagon contact patterns, the three-fold symmetric equiangular hexagon exclusion, the tilted pentagon’s corner contact and pentagonal section, the exclusion of pentagonal octagon sections, and the octagon tilt geometry. The ledger lists the precise statements and the checked decimal bounds. [Claims ledger](CLAIMS.md)

The section theorems identify the whole cube sections of the paper's explicit polygons. The sections in the planes of the three heptagons have exactly 4, 5 and 6 extreme points, and their corner triangles are isosceles with apex angles π/7 and 3π/7. The tilted pentagon's section is a pentagon before the corner contact and a hexagon after it. The parallel square and pentagon families have the stated triangular, quadrilateral, hexagonal and trapezoidal sections. The octagon plane through a main diagonal cuts a rhombus with diagonals √3 and √2, and all eight octagon vertices then lie outside the cube. The diagonal hexagons realize every alternating side ratio in (0, 1]. The equal-width strip presentation of a three-fold symmetric equiangular hexagon is derived from its symmetry and angles, so the heptagon exclusion is proved for the hexagon itself.

See the [verification report](audit/AUDIT.txt) for the build and audit results.

## Read the statements first

1. [NgonsOnCube/Defs.lean](NgonsOnCube/Defs.lean) defines the cube, Euclidean distance, a planar regular polygon with positive circumradius, inscription, and possible side lengths.
2. [NgonsOnCube/Statements.lean](NgonsOnCube/Statements.lean) defines the proposed claims. A `def Claim.X : Prop` is a statement, **not a proof**.
3. [NgonsOnCube.lean](NgonsOnCube.lean) imports the verified library. The width lemma is in `WidthConst`, `WidthCompare`, `WidthFrame`, `WidthTie`, `WidthAngles`, `WidthDescent`, `WidthStat` and `WidthMain`; the unconditional pentagon results are in `PentagonFinal.lean`.
4. [Audit.lean](Audit.lean) restates the completed claims and prints selected axiom dependencies. [AuditStrict.lean](AuditStrict.lean) checks all declarations from the imported project modules and fails on project axioms, unsafe definitions, or dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. It also fails unless every `Claim.X` is proved by a theorem `X` whose type is literally `Claim.X`, and it logs the scanned modules for the driver to cross-check.
5. Whole sections, doubling, the tilted families, and rounding certificates are in [Misc.lean](NgonsOnCube/Misc.lean). Universal face assignments are in [OddContact.lean](NgonsOnCube/OddContact.lean), and the octagon section shape and parity proof are in [OctagonClass.lean](NgonsOnCube/OctagonClass.lean).
6. The extreme-point criterion for plane sections and the corner lists of the plane families are in [SectionShapes.lean](NgonsOnCube/SectionShapes.lean). Their application to the paper's polygons is in [SectionInstances.lean](NgonsOnCube/SectionInstances.lean). The three-fold hexagon strip presentation and the heptagon exclusion for the hexagon are in [HexagonStrips.lean](NgonsOnCube/HexagonStrips.lean).

## Reproduce the audit

Install Lean **4.35.0** through elan if it is not installed. The exact toolchain is in `lean-toolchain`; all nine dependency revisions are fixed by `lake-manifest.json`. A fresh checkout downloads the dependency sources and compiled cache into `.lake/packages`. Do not run `lake update` when reproducing this audit.

From this directory, with Python 3 and Git available:

```text
lake exe cache get
python audit.py --negative-test
```

Use `--output-dir PATH` to choose another location for the audit logs and results.

This checks the compiler version and dependency revisions, creates a new `.audit/run-*` directory, rebuilds the root's entire local import graph from source with `-E hasSorry` (so any admission is a compile error), runs both audits, and cross-checks the scanned modules and proved claims against the sources. With `--negative-test` it confirms that five broken variants are rejected: an admitted theorem before the scanner, one in an imported module, a named claim without a theorem, and admissions after the scanner and in `Audit.lean`. The driver, lakefile, manifest, toolchain and paper hashes are recorded with the result. Its Lean search path excludes all old project build outputs. It also checks that the audited sources did not change during the run. Logs and `results.json` are saved in the run directory. A nonzero exit status means failure. The first Mathlib load can be slow on Windows.

The standard Lake build is also supported:

```powershell
lake build
```

The default targets include the library and both audits. `lakefile.toml` passes `-E hasSorry` to every target, so `lake build` also fails on any admission. For an incremental explicit check:

```powershell
lake env lean -E hasSorry AuditStrict.lean
```

`sh build.sh` runs the same default build and preserves Lake's exit status. Passing a module name intentionally builds only that target.

## Paper reference

The [audit reference](reference/paper-source.txt) preserves the line numbers of the manuscript version used for verification. The [reference notes](SOURCE.md) describe the textual cleanup and record the pinned SHA-256. The final arXiv manuscript uses a different layout.

## Trust boundary

Lean checks the proofs of the stated propositions. The remaining judgement is whether those propositions and definitions express the intended geometry. The audit inspected that correspondence, including Euclidean rather than sup distance, positive radius, boundary contacts, exclusion of single-face polygons, interval endpoints, and the exact constants.

The installed Lean kernel and pinned Mathlib/toolchain artifacts remain trusted dependencies. This audit rebuilds the project's proofs; it is not an independent reimplementation of Lean's kernel or a fresh source rebuild of all Mathlib dependencies. The ledger records the scope of individual proofs, including the separate height-function argument for the Case III heptagon and the Prince Rupert passage result.
