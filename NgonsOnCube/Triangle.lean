import NgonsOnCube.Basic
import NgonsOnCube.Statements

/-!
# Triangles (paper Sec. 3)

* `det_le_one_of_unit_square` (line 302): a triangle with vertices in the unit square
  has area at most `1/2`, i.e. `|det| ≤ 1`.
* `triangleBound` (Theorem `thm:triangle`, line 292): side `≤ √2`.
* `triangleSection` (line 172): the sections `x + y + z = k`, `0 < k ≤ 1`, are inscribed
  equilateral triangles of side `k√2`.
* `table3` (Table 1): the side lengths are exactly `(0, √2]`.

The proof of the bound follows the paper with the projected areas written as
`2 × 2` determinants. If `u, w` are two edge vectors, the three projected determinants are
the components of `u × w`, and the sum of their squares is `|u|²|w|² − (u·w)²`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- A triangle in the unit square has area `≤ 1/2` (line 302). -/
lemma det_le_one_of_unit_square {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1)
    (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 1)
    (hx₃ : 0 ≤ x₃ ∧ x₃ ≤ 1) (hy₃ : 0 ≤ y₃ ∧ y₃ ≤ 1) :
    |(x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)| ≤ 1 := by
  obtain ⟨a1, b1⟩ := hx₁; obtain ⟨a2, b2⟩ := hx₂; obtain ⟨a3, b3⟩ := hx₃
  obtain ⟨c1, d1⟩ := hy₁; obtain ⟨c2, d2⟩ := hy₂; obtain ⟨c3, d3⟩ := hy₃
  rw [abs_le]
  constructor <;>
  nlinarith [mul_nonneg a1 c2, mul_nonneg a1 c3, mul_nonneg a2 c1, mul_nonneg a2 c3,
    mul_nonneg a3 c1, mul_nonneg a3 c2,
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 d3),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 d3),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 d2),
    mul_nonneg a1 (sub_nonneg.2 d2), mul_nonneg a1 (sub_nonneg.2 d3),
    mul_nonneg a2 (sub_nonneg.2 d1), mul_nonneg a2 (sub_nonneg.2 d3),
    mul_nonneg a3 (sub_nonneg.2 d1), mul_nonneg a3 (sub_nonneg.2 d2),
    mul_nonneg c1 (sub_nonneg.2 b2), mul_nonneg c1 (sub_nonneg.2 b3),
    mul_nonneg c2 (sub_nonneg.2 b1), mul_nonneg c2 (sub_nonneg.2 b3),
    mul_nonneg c3 (sub_nonneg.2 b1), mul_nonneg c3 (sub_nonneg.2 b2)]

/-! ### Trigonometric values at the vertices of a triangle -/

lemma angle_three_one : RegPoly.angle 3 1 = π - π / 3 := by
  unfold RegPoly.angle; push_cast; ring

lemma angle_three_two : RegPoly.angle 3 2 = π / 3 + π := by
  unfold RegPoly.angle; push_cast; ring

lemma cos_angle_three_one : cos (RegPoly.angle 3 1) = -1 / 2 := by
  rw [angle_three_one, cos_pi_sub, cos_pi_div_three]; ring
lemma sin_angle_three_one : sin (RegPoly.angle 3 1) = √3 / 2 := by
  rw [angle_three_one, sin_pi_sub, sin_pi_div_three]
lemma cos_angle_three_two : cos (RegPoly.angle 3 2) = -1 / 2 := by
  rw [angle_three_two, cos_add_pi, cos_pi_div_three]; ring
lemma sin_angle_three_two : sin (RegPoly.angle 3 2) = -(√3 / 2) := by
  rw [angle_three_two, sin_add_pi, sin_pi_div_three]

lemma InCube.coord {p : Pt} (h : InCube p) (i : Fin 3) : 0 ≤ p i ∧ p i ≤ 1 := h i

lemma inCube_of_onSurface {p : Pt} (h : OnSurface p) : InCube p := by
  obtain ⟨f, hf⟩ := h; exact hf.1

/-- **Theorem `thm:triangle`** (line 292). -/
theorem triangleBound : Claim.triangleBound := by
  rintro s ⟨P, hP, rfl⟩
  have hc : ∀ j : ℤ, InCube (P.vertex j) := fun j => inCube_of_onSurface (hP.1 j)
  -- coordinates of the three vertices
  have v0 : ∀ i, P.vertex 0 i = P.c i + P.a i := by
    intro i; simp [RegPoly.vertex_apply, RegPoly.angle]
  have v1 : ∀ i, P.vertex 1 i = P.c i - 1 / 2 * P.a i + √3 / 2 * P.b i := by
    intro i; rw [RegPoly.vertex_apply, cos_angle_three_one, sin_angle_three_one]; ring
  have v2 : ∀ i, P.vertex 2 i = P.c i - 1 / 2 * P.a i - √3 / 2 * P.b i := by
    intro i; rw [RegPoly.vertex_apply, cos_angle_three_two, sin_angle_three_two]; ring
  -- each projected determinant is (3√3/2)(aᵢbₖ − aₖbᵢ)
  have hdet : ∀ i k : Fin 3, |(3 * √3 / 2) * (P.a i * P.b k - P.a k * P.b i)| ≤ 1 := by
    intro i k
    have h := det_le_one_of_unit_square ((hc 0) i) ((hc 0) k) ((hc 1) i) ((hc 1) k)
      ((hc 2) i) ((hc 2) k)
    rw [v0, v0, v1, v1, v2, v2] at h
    convert h using 2
    ring
  have hsq : ∀ i k : Fin 3, (27 / 4) * (P.a i * P.b k - P.a k * P.b i) ^ 2 ≤ 1 := by
    intro i k
    have h := hdet i k
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : ((3 * √3 / 2) * (P.a i * P.b k - P.a k * P.b i)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((3 * √3 / 2) * (P.a i * P.b k - P.a k * P.b i))]
    nlinarith [this]
  -- Lagrange's identity: the three 2×2 minors of (a, b) have squares summing to R⁴
  have hlag : (P.a 0 * P.b 1 - P.a 1 * P.b 0) ^ 2 + (P.a 1 * P.b 2 - P.a 2 * P.b 1) ^ 2
      + (P.a 2 * P.b 0 - P.a 0 * P.b 2) ^ 2 = P.R ^ 4 := by
    have ha := P.a_sq; have hb := P.b_sq; have hab := P.ab
    simp only [dot] at ha hb hab
    linear_combination (P.b 0 * P.b 0 + P.b 1 * P.b 1 + P.b 2 * P.b 2) * ha + P.R ^ 2 * hb
      - (P.a 0 * P.b 0 + P.a 1 * P.b 1 + P.a 2 * P.b 2) * hab
  have hR4 : P.R ^ 4 ≤ 4 / 9 := by
    have := hsq 0 1; have := hsq 1 2; have := hsq 2 0
    nlinarith [hlag]
  -- side = 2 R sin(π/3) = √3 R, and 3 R² ≤ 2
  have hside : P.side = √3 * P.R := by
    unfold RegPoly.side
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, sin_pi_div_three]; ring
  rw [hside]
  have hR := P.R_pos
  have hR2 : P.R ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (P.R ^ 2 - 2 / 3)]
  rw [show √2 = √(3 * (2 / 3)) by norm_num, Real.sqrt_mul (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 3)
  rw [show P.R = √(P.R ^ 2) by rw [Real.sqrt_sq hR.le]]
  exact Real.sqrt_le_sqrt hR2

lemma angle_zero (n : ℕ) : RegPoly.angle n 0 = 0 := by simp [RegPoly.angle]

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt6_sq : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

/-- The equilateral triangle cut by `x + y + z = k` (line 172), as a `RegPoly 3`
with vertices `(k,0,0)`, `(0,k,0)`, `(0,0,k)`. -/
def triangleSection (k : ℝ) (hk : 0 < k) : RegPoly 3 where
  c := ![k / 3, k / 3, k / 3]
  a := ![2 * k / 3, -k / 3, -k / 3]
  b := ![0, k * √3 / 3, -(k * √3 / 3)]
  R := k * √6 / 3
  R_pos := by positivity
  a_sq := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(k ^ 2 / 9)) * sqrt6_sq
  b_sq := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (2 * k ^ 2 / 9) * sqrt3_sq - (k ^ 2 / 9) * sqrt6_sq
  ab := by
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

lemma triangleSection_vertex (k : ℝ) (hk : 0 < k) :
    (triangleSection k hk).vertex 0 = ![k, 0, 0] ∧
    (triangleSection k hk).vertex 1 = ![0, k, 0] ∧
    (triangleSection k hk).vertex 2 = ![0, 0, k] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [RegPoly.vertex_apply, triangleSection, angle_zero, cos_angle_three_one,
      sin_angle_three_one, cos_angle_three_two, sin_angle_three_two] <;>
    first
    | ring1
    | linear_combination (k / 6) * sqrt3_sq
    | linear_combination (-(k / 6)) * sqrt3_sq

lemma triangleSection_side (k : ℝ) (hk : 0 < k) : (triangleSection k hk).side = k * √2 := by
  simp only [RegPoly.side, triangleSection]
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, sin_pi_div_three,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  linear_combination (k * √2 / 3) * sqrt3_sq

lemma triangleSection_inscribed (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    Inscribed (triangleSection k hk) := by
  obtain ⟨h0, h1, h2⟩ := triangleSection_vertex k hk
  apply inscribed_of (by norm_num)
  · intro j hj0 hj3
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [h2]] <;>
      intro i <;> fin_cases i <;> simp <;> constructor <;> linarith
  · intro j hj0 hj3
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨1, Or.inl (by rw [h0]; simp)⟩
    · exact ⟨0, Or.inl (by rw [h1]; simp)⟩
    · exact ⟨0, Or.inl (by rw [h2]; simp)⟩
  · intro i
    fin_cases i
    · exact ⟨0, 1, by rw [h0, h1]; simp; exact hk.ne'⟩
    · exact ⟨1, 0, by rw [h0, h1]; simp; exact hk.ne'⟩
    · exact ⟨2, 0, by rw [h0, h2]; simp; exact hk.ne'⟩

/-- Every side length in `(0, √2]` occurs. -/
theorem triangle_mem {s : ℝ} (hs : 0 < s) (hs2 : s ≤ √2) : s ∈ SideLengths 3 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨triangleSection (s / √2) (by positivity),
    triangleSection_inscribed _ _ ((div_le_one h2).2 hs2), ?_⟩
  rw [triangleSection_side]
  field_simp

/-- **Table 1, `n = 3`.** -/
theorem table3 : Claim.table3 := by
  ext s
  constructor
  · intro hs
    refine ⟨?_, triangleBound s hs⟩
    obtain ⟨P, -, rfl⟩ := hs
    unfold RegPoly.side
    have := P.R_pos
    have : 0 < sin (π / (3 : ℕ)) := by
      apply sin_pos_of_pos_of_lt_pi <;> norm_num [pi_pos]
      linarith [pi_pos]
    positivity
  · rintro ⟨hs, hs2⟩
    exact triangle_mem hs hs2

end NgonsOnCube
