import NgonsOnCube

/-! A failing audit, not merely a printed list. Keep this outside the proof library. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  for (name, info) in env.constants.toList do
    let fromProject := match env.getModuleIdxFor? name with
      | some idx => (`NgonsOnCube).isPrefixOf env.header.moduleNames[idx]!
      | none => (`NgonsOnCube).isPrefixOf name
    if fromProject then
      count := count + 1
      if let .thmInfo _ := info then theoremCount := theoremCount + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAIL: project axiom {name}"
      if let .defnInfo v := info then
        if v.safety == .unsafe then
          throwError "AUDIT FAIL: unsafe project definition {name}"
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "AUDIT FAIL: {name} depends on {ax}"
      logInfo m!"AUDIT_DECL {name}: {axioms}"
  if count < 100 ∨ theoremCount < 100 then
    throwError "AUDIT FAIL: unexpectedly small project ({count} declarations, {theoremCount} theorems)"
  -- Every named claim `NgonsOnCube.Claim.X` must be proved by a theorem `NgonsOnCube.X`
  -- whose type is literally `Claim.X` (so no hypothesis can be hidden in its type).
  let mut claims : Nat := 0
  for (name, info) in env.constants.toList do
    if name.getPrefix == `NgonsOnCube.Claim then
      if let .defnInfo _ := info then
        claims := claims + 1
        let thm := (`NgonsOnCube).str name.getString!
        match env.find? thm with
        | some (.thmInfo t) =>
          unless t.type.isConstOf name do
            throwError "AUDIT FAIL: {thm} does not state exactly {name}"
          logInfo m!"AUDIT_CLAIM {name} proved by {thm}"
        | _ => throwError "AUDIT FAIL: claim {name} has no theorem {thm}"
  if claims < 30 then
    throwError "AUDIT FAIL: expected at least 30 named claims, found {claims}"
  -- Record the audited modules so the audit driver can compare them with the sources.
  for m in env.header.moduleNames do
    if (`NgonsOnCube).isPrefixOf m then
      logInfo m!"AUDIT_MODULE {m}"
  logInfo m!"AUDIT PASS: {count} declarations, {theoremCount} theorems, {claims} claims all proved; standard axioms only"

open NgonsOnCube Real

-- Explicit endpoints independently restate the key completed classification statements.
example : SideLengths 3 = Set.Ioc 0 (Real.sqrt 2) := table3
example : SideLengths 4 = Set.Ioc 0 (3 * Real.sqrt 2 / 4) := table4
example : IsGreatest (SideLengths 4) (3 * Real.sqrt 2 / 4) := largestSquare
example : SideLengths 6 = Set.Ioc 0 (Real.sqrt 2 / 2) := table6
example : SideLengths 7 = {sHept4, sHept5, sHept6} := table7
example : sHept4 ≠ sHept5 ∧ sHept4 ≠ sHept6 ∧ sHept5 ≠ sHept6 := table7_distinct
example : SideLengths 8 = {sOct4, sOct6} := table8
example : sOct4 ≠ sOct6 := table8_distinct
example : SideLengths 9 = {Real.sqrt 6 * Real.tan (Real.pi / 18)} := table9
example : SideLengths 11 = ∅ := table11
example : SideLengths 10 = ∅ := table10
example : SideLengths 12 = {(2 * Real.sqrt 6 - 3 * Real.sqrt 2) / 2} := table12
example : ∀ n : ℕ, 3 ≤ n → (SideLengths n).Nonempty → n ≤ 12 := atMostTwelve

-- The pentagon classification, with the paper's radical endpoint written out.
example : Set.Ioc 0 (3 * Real.sqrt 2 / 4) ⊆ SideLengths 4 := squareFamily
example : Set.Ioc 0 sPentPar ⊆ SideLengths 5 := parallelPentagonFamily
example : Set.Ioc sPent0 sPentMax ⊆ SideLengths 5 := tiltedPentagonFamily
example : Set.Ioc 0 sPentMax ⊆ SideLengths 5 := pentagon_all_sizes
example : SideLengths 5 = Set.Ioc 0
    ((Real.sqrt 2 + Real.sqrt 6 + Real.sqrt 10 - Real.sqrt 30) / 2) := table5
example : IsGreatest (SideLengths 5)
    ((Real.sqrt 2 + Real.sqrt 6 + Real.sqrt 10 - Real.sqrt 30) / 2) := largestPentagon
-- The diagonal-width lemma (line 2033), with `τ` written out.
example : ∀ u v : Pt, dot u u = 1 → dot v v = 1 → dot u v = 0 →
    ∃ i : Fin 3, ∃ j : Fin 5,
      Real.sqrt 2 / (3 + Real.sqrt 5 - 2 * Real.sqrt 3) ≤
        |(Real.cos (j * Real.pi / 5) • u + Real.sin (j * Real.pi / 5) • v) i| :=
  decagonWidth
example : Claim.decagonWidthSharp := decagonWidthSharp
example : ∀ n : ℕ, 3 ≤ n → ((SideLengths n).Nonempty ↔ n ≤ 9 ∨ n = 12) := inscribable_iff

-- Whole sections of the three heptagons have exactly 4, 5 and 6 corners (lines 3015–3122).
example : (hept4Poly.wholeSection.extremePoints ℝ).ncard = 4 :=
  hept4_whole_section.2.2.2.2.2
example : (hept5Poly.wholeSection.extremePoints ℝ).ncard = 5 :=
  hept5_whole_section.2.2.2.2.2.2
example : (hept6Poly.wholeSection.extremePoints ℝ).ncard = 6 :=
  hept6_whole_section.2.2.2.2.2.2
-- Apex angles 180°/7 and 540°/7 of the isosceles corner triangles (line 1471).
example : vertexAngle ![0, 0, heptA4 / heptB4] ![heptA4, 0, 0] ![0, heptA4, 0] =
    Real.pi / 7 := hept4_corner_triangle.2.2.2
example : vertexAngle ![0, heptE5, 0] ![heptE5 / heptG5, 0, 0] ![0, 0, heptE5 / heptG5] =
    3 * Real.pi / 7 := hept5_corner_triangle.2.2.2
-- No regular heptagon on the boundary of a three-fold symmetric equiangular hexagon.
example (H : ThreefoldHexagon) (Q : ℝ × ℝ) (R φ : ℝ) (hR : 0 < R) :
    ¬ ∀ j : ℤ, OnHexBoundary H.V (Q + R • dir2 (RegPoly.angle 7 j + φ)) :=
  no_heptagon_in_threefold_hexagon H Q R φ hR

-- Print the statements used for the contact patterns and corner construction.
#check hept_full_axis
#check amp_of_odd_three
#check hept_case_analysis
#check oct_full_axis
#check odd_axis_edge_vertex
#check even_axis_opposite_edges
#check midpoints_regular
#check cornerContact
#print NgonsOnCube.RegPoly
#print NgonsOnCube.Inscribed
#print NgonsOnCube.SideLengths
