import NgonsOnCube.Frame
import NgonsOnCube.Dodecagon

/-!
# Octagons: the two constructions (Sec. 4, Sec. 10, appendix `app:octagons`)

Both octagons use the unit octagon with vertices `(cos θⱼ, sin θⱼ)`, `θⱼ = (2j+1)π/8`,
which are `(±c, ±s)` and `(±s, ±c)` with `c = cos(π/8)`, `s = sin(π/8)` (line 3357).

* `oct4Poly` (line 339, doubling the unit square section `z = ½`):
  `x = ½ + Mξ`, `y = ½ + Mη`, `z = ½`, with `M = 1/(2c)`. Side `√2 − 1`.
* `oct6Poly` (lines 3411–3418): `x = ½ + Hξ + vη`, `y = ½ + Hξ − vη`, `z = ½ + dη`,
  with `R = c + 1/√2 − 1`, `H = R/√2`, `d = 1/(2c)`. Side `2 sin(π/8) R`, which equals
  `(√2 + √(2+√2) − 3√(2−√2))/2` (`oct6Poly_side`, the closed form at line 2678).

All algebra reduces, via `c = (√2 + 1) s`, to the two relations `s² = (2 − √2)/4` and
`√2² = 2`. The `linear_combination` coefficients were found with `tools/lc.py`; Lean
checks them.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### `cos(π/8)` and `sin(π/8)` -/

lemma s8_sq : sin (π / 8) ^ 2 = (2 - √2) / 4 := by
  rw [sin_pi_div_eight, div_pow, Real.sq_sqrt]
  · norm_num
  · nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

lemma s8_pos : 0 < sin (π / 8) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

lemma c8_pos : 0 < cos (π / 8) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma sqrt2_bounds : 1.414 < √2 ∧ √2 < 1.415 := by
  constructor <;> nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

/-- `cos(π/8) = (√2 + 1) sin(π/8)`. -/
lemma c8_eq : cos (π / 8) = sin (π / 8) * (√2 + 1) := by
  have h1 : cos (π / 8) ^ 2 = (sin (π / 8) * (√2 + 1)) ^ 2 := by
    rw [cos_sq', mul_pow, s8_sq]
    linear_combination (√2 / 4) * sqrt2_sq
  have h2 : 0 ≤ sin (π / 8) * (√2 + 1) := by have := s8_pos; positivity
  exact (pow_left_inj₀ c8_pos.le h2 two_ne_zero).1 h1

lemma s8_bounds : 0.382 < sin (π / 8) ∧ sin (π / 8) < 0.383 := by
  have h := s8_sq
  have hp := s8_pos
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  constructor <;> nlinarith

/-! ### The unit octagon -/

lemma oct_angle (j : ℤ) : RegPoly.angle 8 j + π / 8 = (2 * j + 1) * (π / 8) := by
  unfold RegPoly.angle; push_cast; ring

/-! Coordinates `(cos θⱼ, sin θⱼ)` of the unit octagon, `θⱼ = (2j+1)π/8`. -/

lemma octU0 : cos (RegPoly.angle 8 0 + π / 8) = cos (π / 8) ∧
    sin (RegPoly.angle 8 0 + π / 8) = sin (π / 8) := by
  rw [oct_angle]; push_cast; constructor <;> ring_nf

lemma octU1 : cos (RegPoly.angle 8 1 + π / 8) = sin (π / 8) ∧
    sin (RegPoly.angle 8 1 + π / 8) = cos (π / 8) := by
  rw [oct_angle, show (2 * ((1 : ℤ) : ℝ) + 1) * (π / 8) = π / 2 - π / 8 by push_cast; ring]
  exact ⟨by rw [cos_pi_div_two_sub], by rw [sin_pi_div_two_sub]⟩

lemma octU2 : cos (RegPoly.angle 8 2 + π / 8) = -sin (π / 8) ∧
    sin (RegPoly.angle 8 2 + π / 8) = cos (π / 8) := by
  rw [oct_angle, show (2 * ((2 : ℤ) : ℝ) + 1) * (π / 8) = π / 8 + π / 2 by push_cast; ring]
  exact ⟨by rw [cos_add_pi_div_two], by rw [sin_add_pi_div_two]⟩

lemma octU3 : cos (RegPoly.angle 8 3 + π / 8) = -cos (π / 8) ∧
    sin (RegPoly.angle 8 3 + π / 8) = sin (π / 8) := by
  rw [oct_angle, show (2 * ((3 : ℤ) : ℝ) + 1) * (π / 8) = π - π / 8 by push_cast; ring]
  exact ⟨by rw [cos_pi_sub], by rw [sin_pi_sub]⟩

lemma octU4 : cos (RegPoly.angle 8 4 + π / 8) = -cos (π / 8) ∧
    sin (RegPoly.angle 8 4 + π / 8) = -sin (π / 8) := by
  rw [oct_angle, show (2 * ((4 : ℤ) : ℝ) + 1) * (π / 8) = π / 8 + π by push_cast; ring]
  exact ⟨by rw [cos_add_pi], by rw [sin_add_pi]⟩

lemma octU5 : cos (RegPoly.angle 8 5 + π / 8) = -sin (π / 8) ∧
    sin (RegPoly.angle 8 5 + π / 8) = -cos (π / 8) := by
  rw [oct_angle, show (2 * ((5 : ℤ) : ℝ) + 1) * (π / 8) = (π / 2 - π / 8) + π by push_cast; ring]
  exact ⟨by rw [cos_add_pi, cos_pi_div_two_sub], by rw [sin_add_pi, sin_pi_div_two_sub]⟩

lemma octU6 : cos (RegPoly.angle 8 6 + π / 8) = sin (π / 8) ∧
    sin (RegPoly.angle 8 6 + π / 8) = -cos (π / 8) := by
  rw [oct_angle, show (2 * ((6 : ℤ) : ℝ) + 1) * (π / 8) = (π / 8 + π / 2) + π by push_cast; ring]
  exact ⟨by rw [cos_add_pi, cos_add_pi_div_two, neg_neg], by rw [sin_add_pi, sin_add_pi_div_two]⟩

lemma octU7 : cos (RegPoly.angle 8 7 + π / 8) = cos (π / 8) ∧
    sin (RegPoly.angle 8 7 + π / 8) = -sin (π / 8) := by
  rw [oct_angle, show (2 * ((7 : ℤ) : ℝ) + 1) * (π / 8) = (π - π / 8) + π by push_cast; ring]
  exact ⟨by rw [cos_add_pi, cos_pi_sub, neg_neg], by rw [sin_add_pi, sin_pi_sub]⟩

lemma oct_cases {j : ℤ} (hj0 : 0 ≤ j) (hj8 : j < 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega

/-! ### The doubled-square octagon, side `√2 − 1` -/

/-- `M = 1/(2 cos(π/8)) = √2 sin(π/8)`. -/
def oct4M : ℝ := √2 * sin (π / 8)

lemma oct4M_pos : 0 < oct4M := by have := s8_pos; unfold oct4M; positivity

lemma oct4M_mul_c8 : oct4M * cos (π / 8) = 1 / 2 := by
  unfold oct4M; rw [c8_eq]
  linear_combination (√2 * (√2 + 1)) * s8_sq + (-(√2 - 1) / 4) * sqrt2_sq

/-- The octagon of `prop:crosssections`, inscribed in the square section `z = ½`. -/
def oct4Poly : RegPoly 8 :=
  RegPoly.ofFrame 8 ![1 / 2, 1 / 2, 1 / 2] ![oct4M, 0, 0] ![0, oct4M, 0] oct4M oct4M_pos
    (by simp [dot]; ring) (by simp [dot]; ring) (by simp [dot]) (π / 8)

lemma oct4Poly_side : oct4Poly.side = sOct4 := by
  simp only [RegPoly.side, oct4Poly, RegPoly.ofFrame_R, oct4M, sOct4]
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
  linear_combination (2 * √2) * s8_sq + (-1 / 2) * sqrt2_sq

lemma oct4Poly_inscribed : Inscribed oct4Poly := by
  have hM := oct4M_pos
  have hMc := oct4M_mul_c8
  have hs := s8_pos
  have hc := c8_pos
  have hsc : sin (π / 8) ≤ cos (π / 8) := by
    rw [c8_eq]; nlinarith [Real.sqrt_nonneg 2]
  apply inscribed_of' (by norm_num)
  · intro j hj0 hj8 i
    rw [oct4Poly, RegPoly.ofFrame_vertex]
    rcases oct_cases hj0 hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [octU0, octU1, octU2, octU3, octU4, octU5, octU6, octU7] <;>
      fin_cases i <;> simp [-cos_pi_div_eight, -sin_pi_div_eight] <;> (try constructor) <;> nlinarith
  · intro j hj0 hj8
    rcases oct_cases hj0 hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inr (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inr (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU1.1, octU1.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inr (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU2.1, octU2.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨0, Or.inl (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU3.1, octU3.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨0, Or.inl (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU4.1, octU4.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inl (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU5.1, octU5.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inl (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU6.1, octU6.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨0, Or.inr (by rw [oct4Poly, RegPoly.ofFrame_vertex, octU7.1, octU7.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
  · intro i v hv
    fin_cases i
    · rcases hv with rfl | rfl
      · exact ⟨0, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
      · exact ⟨3, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU3.1, octU3.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
    · rcases hv with rfl | rfl
      · exact ⟨1, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU1.1, octU1.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
      · exact ⟨5, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU5.1, octU5.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
    · rcases hv with rfl | rfl
      · exact ⟨0, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]⟩
      · exact ⟨0, by rw [oct4Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]⟩

theorem oct4_mem : sOct4 ∈ SideLengths 8 := ⟨oct4Poly, oct4Poly_inscribed, oct4Poly_side⟩

/-! ### The tilted octagon (appendix `app:octagons`) -/

/-- `R = cos(π/8) + 1/√2 − 1`, written via `cos(π/8) = (√2+1) sin(π/8)`. -/
def oct6R : ℝ := sin (π / 8) * (√2 + 1) + √2 / 2 - 1
/-- `H = R/√2`. -/
def oct6H : ℝ := (√2 * sin (π / 8) - √2 + 2 * sin (π / 8) + 1) / 2
/-- `v`, from `cH + sv = ½`. -/
def oct6v : ℝ := (1 - √2 * sin (π / 8)) / 2
/-- `d = 1/(2 cos(π/8))`. -/
def oct6d : ℝ := √2 * sin (π / 8)

lemma oct6R_pos : 0 < oct6R := by
  obtain ⟨s1, s2⟩ := s8_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  unfold oct6R; nlinarith [mul_pos (by linarith : (0 : ℝ) < sin (π / 8) - 0.382)
    (by linarith : (0 : ℝ) < √2 - 1.414)]

lemma oct6_AA : dot ![oct6H, oct6H, 0] ![oct6H, oct6H, 0] = oct6R ^ 2 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, oct6H, oct6R]
  linear_combination (-(√2 ^ 2 - 2) / 2) * s8_sq + ((√2 - 16 * sin (π / 8)) / 8) * sqrt2_sq

lemma oct6_BB : dot ![oct6v, -oct6v, oct6d] ![oct6v, -oct6v, oct6d] = oct6R ^ 2 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, oct6v, oct6d, oct6R]
  linear_combination ((√2 ^ 2 - 4 * √2 - 2) / 2) * s8_sq
    + (-(√2 + 8 * sin (π / 8) - 4) / 8) * sqrt2_sq

lemma oct6_AB : dot ![oct6H, oct6H, 0] ![oct6v, -oct6v, oct6d] = 0 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- The tilted octagon of Figure `fig:octagon-tilts` (third panel). -/
def oct6Poly : RegPoly 8 :=
  RegPoly.ofFrame 8 ![1 / 2, 1 / 2, 1 / 2] ![oct6H, oct6H, 0] ![oct6v, -oct6v, oct6d] oct6R
    oct6R_pos oct6_AA oct6_BB oct6_AB (π / 8)

/-- Wall contact `cH + sv = ½` (line 3394). -/
lemma oct6_contact : oct6H * cos (π / 8) + oct6v * sin (π / 8) = 1 / 2 := by
  rw [c8_eq]; unfold oct6H oct6v
  linear_combination ((√2 ^ 2 + 2 * √2 + 2) / 2) * s8_sq
    + (-(√2 + 4 * sin (π / 8)) / 8) * sqrt2_sq

/-- Floor/ceiling contact `d c = ½`. -/
lemma oct6_dc : oct6d * cos (π / 8) = 1 / 2 := by
  rw [c8_eq]; unfold oct6d
  linear_combination (√2 * (√2 + 1)) * s8_sq + (-(√2 - 1) / 4) * sqrt2_sq

lemma oct6_v_nonneg : 0 ≤ oct6v := by
  obtain ⟨s1, s2⟩ := s8_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  unfold oct6v; nlinarith [mul_pos (by linarith : (0 : ℝ) < 0.383 - sin (π / 8))
    (by linarith : (0 : ℝ) < √2)]

lemma oct6_v_le_H : oct6v ≤ oct6H := by
  obtain ⟨s1, s2⟩ := s8_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  unfold oct6v oct6H; nlinarith [mul_pos (by linarith : (0 : ℝ) < sin (π / 8) - 0.382)
    (by linarith : (0 : ℝ) < √2 - 1.414)]

lemma oct6Poly_inscribed : Inscribed oct6Poly := by
  have hK := oct6_contact
  have hD := oct6_dc
  have hv := oct6_v_nonneg
  have hvH := oct6_v_le_H
  have hs := s8_pos
  have hc := c8_pos
  have hsc : sin (π / 8) ≤ cos (π / 8) := by
    rw [c8_eq]; nlinarith [Real.sqrt_nonneg 2]
  have hd : 0 ≤ oct6d := by unfold oct6d; positivity
  have hH : 0 ≤ oct6H := le_trans hv hvH
  have hprod := mul_nonneg (sub_nonneg.2 hvH) (sub_nonneg.2 hsc)
  -- the six linear facts behind all coordinate bounds
  have p1 := mul_nonneg hH hs.le
  have p2 := mul_nonneg hv hc.le
  have p3 := mul_nonneg hH hc.le
  have p4 := mul_nonneg hv hs.le
  have p5 := mul_nonneg hd hs.le
  have p6 := mul_nonneg hd (sub_nonneg.2 hsc)
  have q1 : oct6H * sin (π / 8) + oct6v * cos (π / 8) ≤ 1 / 2 := by nlinarith
  have q2 : oct6d * sin (π / 8) ≤ 1 / 2 := by nlinarith
  apply inscribed_of' (by norm_num)
  · intro j hj0 hj8 i
    rw [oct6Poly, RegPoly.ofFrame_vertex]
    rcases oct_cases hj0 hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [octU0, octU1, octU2, octU3, octU4, octU5, octU6, octU7] <;>
      fin_cases i <;> simp [-cos_pi_div_eight, -sin_pi_div_eight] <;> (try constructor) <;>
      linarith
  · intro j hj0 hj8
    rcases oct_cases hj0 hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inr (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨2, Or.inr (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU1.1, octU1.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨2, Or.inr (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU2.1, octU2.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inl (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU3.1, octU3.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨0, Or.inl (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU4.1, octU4.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨2, Or.inl (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU5.1, octU5.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨2, Or.inl (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU6.1, octU6.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
    · exact ⟨1, Or.inr (by rw [oct6Poly, RegPoly.ofFrame_vertex, octU7.1, octU7.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith)⟩
  · intro i v hv'
    fin_cases i
    · rcases hv' with rfl | rfl
      · exact ⟨0, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU0.1, octU0.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
      · exact ⟨4, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU4.1, octU4.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
    · rcases hv' with rfl | rfl
      · exact ⟨7, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU7.1, octU7.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
      · exact ⟨3, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU3.1, octU3.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
    · rcases hv' with rfl | rfl
      · exact ⟨1, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU1.1, octU1.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩
      · exact ⟨5, by rw [oct6Poly, RegPoly.ofFrame_vertex, octU5.1, octU5.2]; simp [-cos_pi_div_eight, -sin_pi_div_eight]; linarith⟩

/-- The side `2 sin(π/8) R` equals the closed form of the octagon theorem (line 2678). -/
lemma oct6Poly_side : oct6Poly.side = sOct6 := by
  simp only [RegPoly.side, oct6Poly, RegPoly.ofFrame_R, oct6R, sOct6]
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
  have hp : √(2 + √2) = 2 * cos (π / 8) := by rw [cos_pi_div_eight]; ring
  have hm : √(2 - √2) = 2 * sin (π / 8) := by rw [sin_pi_div_eight]; ring
  rw [hp, hm, c8_eq]
  linear_combination (2 * (√2 + 1)) * s8_sq + (-1 / 2) * sqrt2_sq

/-- The side in the form of Sec. 10 (line 2665): `2 sin(π/8)(cos(π/8) + √2/2 − 1)`. -/
lemma sOct6_eq_text : sOct6 = 2 * sin (π / 8) * (cos (π / 8) + √2 / 2 - 1) := by
  rw [← oct6Poly_side]
  simp only [RegPoly.side, oct6Poly, RegPoly.ofFrame_R, oct6R, c8_eq]
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]; ring

theorem oct6_mem : sOct6 ∈ SideLengths 8 := ⟨oct6Poly, oct6Poly_inscribed, oct6Poly_side⟩

/-- The two octagon sides are different: `√2 − 1 ≈ 0.414 < 0.48 < s₆` (Table 1, `n = 8`). -/
theorem table8_distinct : Claim.table8_distinct := by
  have h6 : sOct6 = 2 * sin (π / 8) * oct6R := by
    rw [← oct6Poly_side]; simp only [RegPoly.side, oct6Poly, RegPoly.ofFrame_R]
    rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]; ring
  obtain ⟨s1, s2⟩ := s8_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  have hR : 0.62 < oct6R := by
    unfold oct6R; nlinarith [mul_pos (by linarith : (0 : ℝ) < sin (π / 8) - 0.382)
      (by linarith : (0 : ℝ) < √2 - 1.414)]
  have : 0.47 < sOct6 := by rw [h6]; nlinarith
  unfold Claim.table8_distinct sOct4
  intro h; rw [← h] at this; linarith

/-- **Proposition `prop:crosssections`** (line 351): the doubling procedure gives hexagons
of every side in `(0, √2/3]`, the octagon `√2 − 1` and the dodecagon. -/
theorem doubling : Claim.doubling := by
  refine ⟨fun s hs => hexagonFamily ⟨hs.1, hs.2.trans ?_⟩, oct4_mem, dodecagon_mem⟩
  have : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  linarith

end NgonsOnCube
