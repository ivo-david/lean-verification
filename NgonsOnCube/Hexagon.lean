import NgonsOnCube.Triangle

/-!
# Hexagons (paper Sec. 6, Theorem `thm:largesthexagon`)

* `hexagonFamily` (line 1133): the hexagon with vertices the cyclic permutations of
  `(2r, r, 0)` and `(r, 2r, 0)`, `0 < r ≤ 1/2`, has side `√2 r`. The construction below gives its vertices explicitly.
* `largestHexagon` (line 1266): side `≤ √2/2`.
* `table6`.

The bound uses the same idea as the paper (each coordinate of the circumscribing circle
has range `≤ 1`), but runs it on the three pairs of opposite vertices instead of the incircle:
* vertices `j` and `j+3` are antipodal, so `|2⟨mᵢ, w_j⟩| ≤ 1` for the three directions `w_j`
  (`mᵢ = (aᵢ, bᵢ)`);
* elementary algebra (`hex_coord_bound`) then gives `aᵢ² + bᵢ² ≤ 1/3`;
* summing over `i` gives `2R² ≤ 1`, and the hexagon's side is `R`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Trigonometric values at the vertices of a hexagon -/

lemma cos_angle_six (j : ℤ) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) :
    cos (RegPoly.angle 6 j) = if j = 1 ∨ j = 5 then 1 / 2 else -1 / 2 := by
  rcases hj with rfl | rfl | rfl | rfl <;> simp only [RegPoly.angle] <;> push_cast
  · rw [show 2 * π * 1 / 6 = π / 3 by ring, cos_pi_div_three]; norm_num
  · rw [show 2 * π * 2 / 6 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  · rw [show 2 * π * 4 / 6 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; norm_num
  · rw [show 2 * π * 5 / 6 = -(π / 3) + 2 * π by ring, cos_add_two_pi, cos_neg,
      cos_pi_div_three]; norm_num

lemma sin_angle_six (j : ℤ) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) :
    sin (RegPoly.angle 6 j) = if j = 1 ∨ j = 2 then √3 / 2 else -(√3 / 2) := by
  rcases hj with rfl | rfl | rfl | rfl <;> simp only [RegPoly.angle] <;> push_cast
  · rw [show 2 * π * 1 / 6 = π / 3 by ring, sin_pi_div_three]; norm_num
  · rw [show 2 * π * 2 / 6 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]; norm_num
  · rw [show 2 * π * 4 / 6 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]; norm_num
  · rw [show 2 * π * 5 / 6 = -(π / 3) + 2 * π by ring, sin_add_two_pi, sin_neg,
      sin_pi_div_three]; norm_num

lemma angle_six_three : RegPoly.angle 6 3 = π := by
  unfold RegPoly.angle; push_cast; ring

/-- The six vertices of a regular hexagon in terms of `c, a, b`. -/
lemma hex_vertices {P : RegPoly 6} (i : Fin 3) :
    P.vertex 0 i = P.c i + P.a i ∧
    P.vertex 1 i = P.c i + 1 / 2 * P.a i + √3 / 2 * P.b i ∧
    P.vertex 2 i = P.c i - 1 / 2 * P.a i + √3 / 2 * P.b i ∧
    P.vertex 3 i = P.c i - P.a i ∧
    P.vertex 4 i = P.c i - 1 / 2 * P.a i - √3 / 2 * P.b i ∧
    P.vertex 5 i = P.c i + 1 / 2 * P.a i - √3 / 2 * P.b i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [RegPoly.vertex_apply]
  · simp [angle_zero]
  · rw [cos_angle_six 1 (by norm_num), sin_angle_six 1 (by norm_num)]; norm_num
  · rw [cos_angle_six 2 (by norm_num), sin_angle_six 2 (by norm_num)]; norm_num; ring
  · rw [angle_six_three, cos_pi, sin_pi]; ring
  · rw [cos_angle_six 4 (by norm_num), sin_angle_six 4 (by norm_num)]; norm_num; ring
  · rw [cos_angle_six 5 (by norm_num), sin_angle_six 5 (by norm_num)]; norm_num; ring

/-- Elementary core of the hexagon bound: if `|2x| ≤ 1` and `|x ± u| ≤ 1`, then
`3x² + u² ≤ 1`. -/
lemma hex_coord_bound {x u : ℝ} (h1 : |2 * x| ≤ 1) (h2 : |x + u| ≤ 1) (h3 : |x - u| ≤ 1) :
    3 * x ^ 2 + u ^ 2 ≤ 1 := by
  rw [abs_le] at h1 h2 h3
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2; obtain ⟨h3a, h3b⟩ := h3
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x - u) (by linarith : (0 : ℝ) ≤ 1 + x - u),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x + u) (by linarith : (0 : ℝ) ≤ 1 + x + u),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x - u) (by linarith : (0 : ℝ) ≤ 1 - x + u),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + x - u) (by linarith : (0 : ℝ) ≤ 1 + x + u),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * x) (by linarith : (0 : ℝ) ≤ 1 + 2 * x)]

/-- From two points of the cube: `|p - q| ≤ 1` coordinatewise. -/
lemma abs_sub_le_one {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) : |p - q| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- **Theorem `thm:largesthexagon`**, upper bound (line 1266). -/
theorem hexagon_bound {s : ℝ} (hs : s ∈ SideLengths 6) : s ≤ √2 / 2 := by
  obtain ⟨P, hP, rfl⟩ := hs
  have hc : ∀ j : ℤ, InCube (P.vertex j) := fun j => inCube_of_onSurface (hP.1 j)
  have hcoord : ∀ i : Fin 3, P.a i ^ 2 + P.b i ^ 2 ≤ 1 / 3 := by
    intro i
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hex_vertices (P := P) i
    have e0 := abs_sub_le_one ((hc 0) i) ((hc 3) i)
    have e1 := abs_sub_le_one ((hc 1) i) ((hc 4) i)
    have e2 := abs_sub_le_one ((hc 5) i) ((hc 2) i)
    rw [v0, v3] at e0; rw [v1, v4] at e1; rw [v5, v2] at e2
    have key := hex_coord_bound (x := P.a i) (u := √3 * P.b i)
      (by convert e0 using 2; ring) (by convert e1 using 2; ring)
      (by convert e2 using 2; ring)
    nlinarith [sqrt3_sq]
  have hsum := P.sum_sq_coeffs
  have hR2 : P.R ^ 2 ≤ 1 / 2 := by
    have := hcoord 0; have := hcoord 1; have := hcoord 2; linarith
  have hside : P.side = P.R := by
    unfold RegPoly.side
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, show π / 6 = π / 6 by rfl, sin_pi_div_six]; ring
  rw [hside]
  have hR := P.R_pos
  have h22 : √2 / 2 = √(1 / 2) := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h22, show P.R = √(P.R ^ 2) by rw [Real.sqrt_sq hR.le]]
  exact Real.sqrt_le_sqrt hR2

/-- The hexagon through the cyclic permutations of `(2r, r, 0)` (lines 1133–1263). -/
def hexagonSection (r : ℝ) (hr : 0 < r) : RegPoly 6 where
  c := ![r, r, r]
  a := ![r, 0, -r]
  b := ![-(r * √3 / 3), 2 * (r * √3 / 3), -(r * √3 / 3)]
  R := r * √2
  R_pos := by positivity
  a_sq := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(r ^ 2)) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  b_sq := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (2 * r ^ 2 / 3) * sqrt3_sq - r ^ 2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  ab := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

lemma hexagonSection_vertex (r : ℝ) (hr : 0 < r) :
    (hexagonSection r hr).vertex 0 = ![2 * r, r, 0] ∧
    (hexagonSection r hr).vertex 1 = ![r, 2 * r, 0] ∧
    (hexagonSection r hr).vertex 2 = ![0, 2 * r, r] ∧
    (hexagonSection r hr).vertex 3 = ![0, r, 2 * r] ∧
    (hexagonSection r hr).vertex 4 = ![r, 0, 2 * r] ∧
    (hexagonSection r hr).vertex 5 = ![2 * r, 0, r] := by
  have H := fun i => hex_vertices (P := hexagonSection r hr) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;>
    simp only [(H i).1, (H i).2.1, (H i).2.2.1, (H i).2.2.2.1, (H i).2.2.2.2.1,
      (H i).2.2.2.2.2] <;>
    fin_cases i <;>
    simp [hexagonSection] <;>
    first
    | ring1
    | linear_combination (r / 6) * sqrt3_sq
    | linear_combination (-(r / 6)) * sqrt3_sq
    | linear_combination (r / 3) * sqrt3_sq
    | linear_combination (-(r / 3)) * sqrt3_sq

lemma hexagonSection_side (r : ℝ) (hr : 0 < r) : (hexagonSection r hr).side = r * √2 := by
  simp only [RegPoly.side, hexagonSection]
  rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, sin_pi_div_six]; ring

lemma hexagonSection_inscribed (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    Inscribed (hexagonSection r hr) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagonSection_vertex r hr
  apply inscribed_of (by norm_num)
  · intro j hj0 hj6
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, h3, h4, h5] <;>
      intro i <;> fin_cases i <;> simp <;> constructor <;> linarith
  · intro j hj0 hj6
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl (by rw [h0]; simp)⟩
    · exact ⟨2, Or.inl (by rw [h1]; simp)⟩
    · exact ⟨0, Or.inl (by rw [h2]; simp)⟩
    · exact ⟨0, Or.inl (by rw [h3]; simp)⟩
    · exact ⟨1, Or.inl (by rw [h4]; simp)⟩
    · exact ⟨1, Or.inl (by rw [h5]; simp)⟩
  · intro i
    fin_cases i
    · exact ⟨0, 2, by rw [h0, h2]; simp; exact hr.ne'⟩
    · exact ⟨1, 4, by rw [h1, h4]; simp; exact hr.ne'⟩
    · exact ⟨3, 0, by rw [h3, h0]; simp; exact hr.ne'⟩

/-- **Parallel hexagon family** (line 1133). -/
theorem hexagonFamily : Claim.hexagonFamily := by
  rintro s ⟨hs, hs2⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨hexagonSection (s / √2) (by positivity), hexagonSection_inscribed _ _ ?_, ?_⟩
  · rw [div_le_iff₀ h2]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · rw [hexagonSection_side]; field_simp

/-- **Theorem `thm:largesthexagon`** (line 1266). -/
theorem largestHexagon : Claim.largestHexagon :=
  ⟨hexagonFamily ⟨by positivity, le_rfl⟩, fun _ hs => hexagon_bound hs⟩

lemma side_pos {n : ℕ} (hn : 2 ≤ n) (P : RegPoly n) : 0 < P.side := by
  unfold RegPoly.side
  have := P.R_pos
  have : 0 < sin (π / n) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  positivity

/-- **Table 1, `n = 6`.** -/
theorem table6 : Claim.table6 := by
  ext s
  constructor
  · intro hs
    refine ⟨?_, hexagon_bound hs⟩
    obtain ⟨P, -, rfl⟩ := hs
    exact side_pos (by norm_num) P
  · intro hs
    exact hexagonFamily hs

end NgonsOnCube
