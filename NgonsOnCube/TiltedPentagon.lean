import NgonsOnCube.Pentagon

/-!
# The tilted pentagon family (Sec. 8, appendix `app:tilted-pentagon`)

With `φ = (1+√5)/2`, `r = s/√2` and `z² = φ²(−φr² + 2φ²r − 2)` (equation
`eq:app-pentagon-height`, line 3148), the paper's vertices (lines 3137–3145) are
`A = (0, r, z)`, `B = (1 − φr, 1, z/φ²)`, `C = (φ(1−r), φ(1−r), 0)`,
`D = (1, 1 − φr, z/φ²)` and `E = (r, 0, z)`.

* `tpPoly r`: for `r₀ < r ≤ r_max` these form a regular pentagon inscribed in the cube,
  with side `√2 r`.
* `tpR0_eq` (line 3164): `√2 r₀ = 1/(φ cos(π/20)) = s₀`, and `tpRmax_eq`:
  `√2 r_max = s_max`.
* `tiltedPentagonFamily` (line 2024): every side in `(s₀, s_max]` occurs.

The regular-pentagon structure is `G + cos(2π(j−2)/5) Â + sin(2π(j−2)/5) B̂`, where `G` is
the centroid, `Â = C − G` and `B̂ ∥ (1, −1, 0)`. Certificates come from `tools/lc.py`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### The golden ratio and the constants `r₀`, `r_max` -/

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; linear_combination (1 / 4) * sqrt5_sq

lemma phi_bounds : 1.618 < phi ∧ phi < 1.6185 := by
  obtain ⟨b1, b2⟩ := sqrt5_bounds; unfold phi; constructor <;> linarith

lemma phi_pos : 0 < phi := by linarith [phi_bounds.1]

/-- `√(3 − φ)`. -/
def tpU : ℝ := √(3 - phi)
/-- `r₀ = φ − √(3 − φ)` (line 3161). -/
def tpR0 : ℝ := phi - tpU
/-- `r_max = φ − √3/φ` (line 3162). -/
def tpRmax : ℝ := phi - √3 / phi
/-- `z² = φ²(−φr² + 2φ²r − 2)` (equation `eq:app-pentagon-height`). -/
def tpG (r : ℝ) : ℝ := phi ^ 2 * (-phi * r ^ 2 + 2 * phi ^ 2 * r - 2)

lemma tpU_sq : tpU ^ 2 = 3 - phi := Real.sq_sqrt (by linarith [phi_bounds.2])

lemma tpU_bounds : 1.1753 < tpU ∧ tpU < 1.1756 := by
  have h := tpU_sq
  have h0 : 0 ≤ tpU := Real.sqrt_nonneg _
  obtain ⟨p1, p2⟩ := phi_bounds
  constructor <;> nlinarith

lemma tpR0_bounds : 0.442 < tpR0 ∧ tpR0 < 0.444 := by
  obtain ⟨p1, p2⟩ := phi_bounds; obtain ⟨u1, u2⟩ := tpU_bounds
  unfold tpR0; constructor <;> linarith

lemma tpRmax_bounds : 0.546 < tpRmax ∧ tpRmax < 0.549 := by
  obtain ⟨p1, p2⟩ := phi_bounds
  obtain ⟨a1, a2⟩ := sqrt3_bounds
  have hp := phi_pos
  have ht : √3 / phi * phi = √3 := by field_simp
  have t0 : 0 ≤ √3 / phi := by positivity
  unfold tpRmax; constructor <;> nlinarith

lemma tpG_eq (r : ℝ) : tpG r = phi ^ 3 * (3 - phi - (phi - r) ^ 2) := by
  unfold tpG phi
  linear_combination ((√5 + 1) ^ 2 * (√5 + 5) / 32) * sqrt5_sq

lemma tpG_pos {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) : 0 < tpG r := by
  rw [tpG_eq]
  have hp := phi_pos
  have hu := tpU_sq
  obtain ⟨m1, m2⟩ := tpRmax_bounds
  obtain ⟨p1, p2⟩ := phi_bounds
  have a : 0 < phi - r := by linarith
  have b : phi - r < tpU := by unfold tpR0 at h0; linarith
  have : (phi - r) ^ 2 < tpU ^ 2 := by nlinarith
  have : 0 < 3 - phi - (phi - r) ^ 2 := by linarith
  positivity

lemma tpG_le_one {r : ℝ} (h1 : r ≤ tpRmax) : tpG r ≤ 1 := by
  rw [tpG_eq]
  have hp := phi_pos
  have hpr : √3 / phi ≤ phi - r := by unfold tpRmax at h1; linarith
  have h3 : (√3 / phi) ^ 2 * phi ^ 3 = 3 * phi := by
    rw [div_pow, sqrt3_sq]; field_simp
  have hsq : (√3 / phi) ^ 2 ≤ (phi - r) ^ 2 := by
    have : 0 ≤ √3 / phi := by positivity
    nlinarith
  have key : phi ^ 3 * (3 - phi) - 3 * phi = 1 := by
    unfold phi; linear_combination (-(√5 ^ 2 - 2 * √5 - 7) / 16) * sqrt5_sq
  have hp3 : 0 < phi ^ 3 := by positivity
  nlinarith

/-! ### The vertices and the regular-pentagon structure -/

/-- The paper's vertices `A, B, C, D, E` (lines 3140–3143), as functions of `r` and `z`. -/
def tpP (r z : ℝ) (j : ℕ) : Pt :=
  match j with
  | 0 => ![0, r, z]
  | 1 => ![1 - phi * r, 1, z * ((3 - √5) / 2)]
  | 2 => ![phi * (1 - r), phi * (1 - r), 0]
  | 3 => ![1, 1 - phi * r, z * ((3 - √5) / 2)]
  | _ => ![r, 0, z]

/-- Centroid. -/
def tpCen (r z : ℝ) : Pt :=
  ![(√5 + 5 - 2 * r * √5) / 10, (√5 + 5 - 2 * r * √5) / 10, z * (5 - √5) / 5]
/-- `Â = C − G`. -/
def tpAv (r z : ℝ) : Pt :=
  ![(4 * √5 - 3 * r * √5 - 5 * r) / 10, (4 * √5 - 3 * r * √5 - 5 * r) / 10, z * (√5 - 5) / 5]
/-- `B̂ = (D − B)/(2 sin 72°)`, written without division. -/
def tpBv (r : ℝ) : Pt :=
  ![phi * r * pS * (5 - √5) / 5, -(phi * r * pS * (5 - √5) / 5), 0]

lemma tpAv_sq {r z : ℝ} (hz : z ^ 2 = tpG r) :
    dot (tpAv r z) (tpAv r z) = r ^ 2 * ((√5 + 5) / 5) := by
  simp only [dot, tpAv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  unfold tpG phi at hz
  linear_combination ((5 * r ^ 2 * √5 ^ 2 + 13 * r ^ 2 - 5 * r * √5 ^ 3 - 5 * r * √5 ^ 2
    + 5 * r * √5 - 3 * r + 20 * √5 + 4 * z ^ 2 + 12) / 100) * sqrt5_sq
    + (-2 * (√5 - 3) / 5) * hz

lemma tpBv_sq (r : ℝ) : dot (tpBv r) (tpBv r) = r ^ 2 * ((√5 + 5) / 5) := by
  simp only [dot, tpBv, phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (pS ^ 2 * r ^ 2 * (√5 ^ 2 - 8 * √5 + 11) / 50) * sqrt5_sq
    + (8 * r ^ 2 / 5) * pS_sq

lemma tpAB (r z : ℝ) : dot (tpAv r z) (tpBv r) = 0 := by
  simp only [dot, tpAv, tpBv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Circumradius `r √((5 + √5)/5)`. -/
def tpRad (r : ℝ) : ℝ := r * √((√5 + 5) / 5)

lemma tpRad_sq (r : ℝ) : tpRad r ^ 2 = r ^ 2 * ((√5 + 5) / 5) := by
  unfold tpRad; rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `cos`/`sin` of `2π(j−2)/5`. -/
lemma tp_cs (j : ℕ) (hj : j < 5) :
    (j = 0 ∧ cos (RegPoly.angle 5 j + -(4 * π / 5)) = -((1 + √5) / 4) ∧
      sin (RegPoly.angle 5 j + -(4 * π / 5)) = -(pS * (√5 - 1) / 2)) ∨
    (j = 1 ∧ cos (RegPoly.angle 5 j + -(4 * π / 5)) = (√5 - 1) / 4 ∧
      sin (RegPoly.angle 5 j + -(4 * π / 5)) = -pS) ∨
    (j = 2 ∧ cos (RegPoly.angle 5 j + -(4 * π / 5)) = 1 ∧
      sin (RegPoly.angle 5 j + -(4 * π / 5)) = 0) ∨
    (j = 3 ∧ cos (RegPoly.angle 5 j + -(4 * π / 5)) = (√5 - 1) / 4 ∧
      sin (RegPoly.angle 5 j + -(4 * π / 5)) = pS) ∨
    (j = 4 ∧ cos (RegPoly.angle 5 j + -(4 * π / 5)) = -((1 + √5) / 4) ∧
      sin (RegPoly.angle 5 j + -(4 * π / 5)) = pS * (√5 - 1) / 2) := by
  interval_cases j <;> simp only [RegPoly.angle] <;> push_cast
  · left; refine ⟨trivial, ?_, ?_⟩
    · rw [show 2 * π * 0 / 5 + -(4 * π / 5) = -(π - π / 5) by ring, cos_neg, cos_pi_sub,
        cos_pi_div_five]
    · rw [show 2 * π * 0 / 5 + -(4 * π / 5) = -(π - π / 5) by ring, sin_neg, sin_pi_sub,
        sin_pi_div_five_eq]
  · right; left; refine ⟨trivial, ?_, ?_⟩
    · rw [show 2 * π * 1 / 5 + -(4 * π / 5) = -(2 * π / 5) by ring, cos_neg,
        cos_two_pi_div_five]
    · rw [show 2 * π * 1 / 5 + -(4 * π / 5) = -(2 * π / 5) by ring, sin_neg]; rfl
  · right; right; left; refine ⟨trivial, ?_, ?_⟩
    · rw [show 2 * π * 2 / 5 + -(4 * π / 5) = 0 by ring, cos_zero]
    · rw [show 2 * π * 2 / 5 + -(4 * π / 5) = 0 by ring, sin_zero]
  · right; right; right; left; refine ⟨trivial, ?_, ?_⟩
    · rw [show 2 * π * 3 / 5 + -(4 * π / 5) = 2 * π / 5 by ring, cos_two_pi_div_five]
    · rw [show 2 * π * 3 / 5 + -(4 * π / 5) = 2 * π / 5 by ring]; rfl
  · right; right; right; right; refine ⟨trivial, ?_, ?_⟩
    · rw [show 2 * π * 4 / 5 + -(4 * π / 5) = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]
    · rw [show 2 * π * 4 / 5 + -(4 * π / 5) = π - π / 5 by ring, sin_pi_sub,
        sin_pi_div_five_eq]

/-- `G + cos(2π(j−2)/5) Â + sin(2π(j−2)/5) B̂` is the paper's vertex `j`. -/
lemma tp_base (r z : ℝ) (j : ℕ) (hj : j < 5) (k : Fin 3) :
    tpCen r z k + cos (RegPoly.angle 5 j + -(4 * π / 5)) * tpAv r z k
      + sin (RegPoly.angle 5 j + -(4 * π / 5)) * tpBv r k = tpP r z j k := by
  rcases tp_cs j hj with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ <;> rw [h1, h2] <;> fin_cases k <;>
    simp only [tpCen, tpAv, tpBv, tpP, phi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · linear_combination ((pS ^ 2 * r * √5 - 5 * pS ^ 2 * r + 2 * r - 2) / 20) * sqrt5_sq
      + (r * (√5 - 5) / 5) * pS_sq
  · linear_combination (-(pS ^ 2 * r * √5 - 5 * pS ^ 2 * r - r + 2) / 20) * sqrt5_sq
      + (-r * (√5 - 5) / 5) * pS_sq
  · linear_combination (-z / 20) * sqrt5_sq
  · linear_combination ((4 * pS ^ 2 * r - 5 * r + 4) / 40) * sqrt5_sq + (-2 * r * √5 / 5) * pS_sq
  · linear_combination (-(4 * pS ^ 2 * r + r - 4) / 40) * sqrt5_sq + (2 * r * √5 / 5) * pS_sq
  · linear_combination (z / 20) * sqrt5_sq
  · ring
  · ring
  · ring
  · linear_combination (-(4 * pS ^ 2 * r + r - 4) / 40) * sqrt5_sq + (2 * r * √5 / 5) * pS_sq
  · linear_combination ((4 * pS ^ 2 * r - 5 * r + 4) / 40) * sqrt5_sq + (-2 * r * √5 / 5) * pS_sq
  · linear_combination (z / 20) * sqrt5_sq
  · linear_combination (-(pS ^ 2 * r * √5 - 5 * pS ^ 2 * r - r + 2) / 20) * sqrt5_sq
      + (-r * (√5 - 5) / 5) * pS_sq
  · linear_combination ((pS ^ 2 * r * √5 - 5 * pS ^ 2 * r + 2 * r - 2) / 20) * sqrt5_sq
      + (r * (√5 - 5) / 5) * pS_sq
  · linear_combination (-z / 20) * sqrt5_sq

/-! ### The family -/

/-- The height `z = √(φ²(−φr² + 2φ²r − 2))`. -/
def tpZ (r : ℝ) : ℝ := √(tpG r)

lemma tpRad_pos {r : ℝ} (hr : 0 < r) : 0 < tpRad r := by
  unfold tpRad; have : 0 < √((√5 + 5) / 5) := Real.sqrt_pos.2 (by positivity); positivity

/-- The tilted pentagon `A, B, C, D, E` for the parameter `r`. -/
def tpPoly (r : ℝ) (hr : 0 < r) (hz : tpZ r ^ 2 = tpG r) : RegPoly 5 :=
  RegPoly.ofFrame 5 (tpCen r (tpZ r)) (tpAv r (tpZ r)) (tpBv r) (tpRad r) (tpRad_pos hr)
    (by rw [tpAv_sq hz, tpRad_sq]) (by rw [tpBv_sq, tpRad_sq]) (tpAB _ _) (-(4 * π / 5))

lemma tpPoly_vertex {r : ℝ} (hr : 0 < r) (hz : tpZ r ^ 2 = tpG r) (j : ℕ) (hj : j < 5)
    (k : Fin 3) : (tpPoly r hr hz).vertex j k = tpP r (tpZ r) j k := by
  rw [tpPoly, RegPoly.ofFrame_vertex, tp_base _ _ j hj k]

lemma tp_range {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) :
    0 < r ∧ tpZ r ^ 2 = tpG r ∧ 0 < tpZ r ∧ tpZ r ≤ 1 := by
  have hg := tpG_pos h0 h1
  have hg1 := tpG_le_one h1
  refine ⟨by linarith [tpR0_bounds.1], Real.sq_sqrt hg.le, Real.sqrt_pos.2 hg, ?_⟩
  unfold tpZ; rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hg1

lemma tpPoly_inscribed {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) (hr : 0 < r)
    (hz : tpZ r ^ 2 = tpG r) : Inscribed (tpPoly r hr hz) := by
  obtain ⟨-, -, z0, z1⟩ := tp_range h0 h1
  obtain ⟨a1, a2⟩ := tpR0_bounds
  obtain ⟨m1, m2⟩ := tpRmax_bounds
  obtain ⟨p1, p2⟩ := phi_bounds
  obtain ⟨b1, b2⟩ := sqrt5_bounds
  have V := tpPoly_vertex hr hz
  have cases5 : ∀ j : ℤ, 0 ≤ j → j < 5 → ∃ m : ℕ, m < 5 ∧ j = m := fun j h0 h5 =>
    ⟨j.toNat, by omega, by omega⟩
  apply inscribed_of' (by norm_num)
  · intro j hj0 hj5 k
    obtain ⟨m, hm, rfl⟩ := cases5 j hj0 hj5
    rw [V m hm k]
    interval_cases m <;> fin_cases k <;> simp [tpP] <;> constructor <;> nlinarith
  · intro j hj0 hj5
    obtain ⟨m, hm, rfl⟩ := cases5 j hj0 hj5
    interval_cases m
    · exact ⟨0, Or.inl (by rw [V 0 (by norm_num)]; simp [tpP])⟩
    · exact ⟨1, Or.inr (by rw [V 1 (by norm_num)]; simp [tpP])⟩
    · exact ⟨2, Or.inl (by rw [V 2 (by norm_num)]; simp [tpP])⟩
    · exact ⟨0, Or.inr (by rw [V 3 (by norm_num)]; simp [tpP])⟩
    · exact ⟨1, Or.inl (by rw [V 4 (by norm_num)]; simp [tpP])⟩
  · intro k v hv
    have V0 := fun k => V 0 (by norm_num) k
    have V1 := fun k => V 1 (by norm_num) k
    have V2 := fun k => V 2 (by norm_num) k
    have V3 := fun k => V 3 (by norm_num) k
    have V4 := fun k => V 4 (by norm_num) k
    push_cast at V0 V1 V2 V3 V4
    fin_cases k <;> rcases hv with rfl | rfl
    · exact ⟨3, by rw [V3]; simp [tpP]⟩
    · exact ⟨0, by rw [V0]; simp [tpP]⟩
    · exact ⟨1, by rw [V1]; simp [tpP]⟩
    · exact ⟨4, by rw [V4]; simp [tpP]⟩
    · exact ⟨0, by rw [V0]; simp [tpP]; exact z0.ne'⟩
    · exact ⟨2, by rw [V2]; simp [tpP]⟩

lemma tpPoly_side {r : ℝ} (hr : 0 < r) (hz : tpZ r ^ 2 = tpG r) :
    (tpPoly r hr hz).side = √2 * r := by
  rw [← RegPoly.eDist_vertex_succ _ (by norm_num) 0]
  have V0 := fun k => tpPoly_vertex hr hz 0 (by norm_num) k
  have V1 := fun k => tpPoly_vertex hr hz 1 (by norm_num) k
  push_cast at V0 V1
  unfold eDist sqDist dot
  simp only [Pi.sub_apply, zero_add, V0, V1]
  simp only [tpP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hz' := hz
  unfold tpG phi at hz'
  rw [show (1 - phi * r - 0) * (1 - phi * r - 0) + (1 - r) * (1 - r)
      + (tpZ r * ((3 - √5) / 2) - tpZ r) * (tpZ r * ((3 - √5) / 2) - tpZ r) = 2 * r ^ 2 by
    unfold phi
    linear_combination ((r ^ 2 * √5 ^ 2 + 3 * r ^ 2 - r * √5 ^ 3 - r * √5 ^ 2 + r * √5 + 9 * r
      + 4 * √5 + 4 * tpZ r ^ 2 - 4) / 16) * sqrt5_sq + (-(√5 - 3) / 2) * hz']
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]

/-! ### The endpoints `s₀ = √2 r₀` and `s_max = √2 r_max` (line 3164) -/

lemma tpRmax_eq : √2 * tpRmax = sPentMax := by
  have hp := phi_pos
  have hinv : √3 / phi = √3 * (√5 - 1) / 2 := by
    rw [div_eq_div_iff hp.ne' (by norm_num)]; unfold phi
    linear_combination (-√3 / 2) * sqrt5_sq
  unfold tpRmax sPentMax
  rw [hinv, sqrt6_eq, sqrt10_eq, sqrt30_eq]; unfold phi; ring

lemma cos_pi_div_ten_sq : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
  rw [cos_sq, show 2 * (π / 10) = π / 5 by ring, cos_pi_div_five]; ring

lemma cos_pi_div_ten_pos : 0 < cos (π / 10) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- `√(3 − φ) = (√5 − 1) cos(π/10)`. -/
lemma tpU_eq : tpU = (√5 - 1) * cos (π / 10) := by
  have h1 : 0 ≤ (√5 - 1) * cos (π / 10) := by
    have := cos_pi_div_ten_pos; nlinarith [sqrt5_bounds.1]
  refine (pow_left_inj₀ (Real.sqrt_nonneg _) h1 two_ne_zero).1 ?_
  have hu := tpU_sq
  unfold tpU at hu
  rw [hu, mul_pow, cos_pi_div_ten_sq]; unfold phi
  linear_combination (-(√5 + 3) / 8) * sqrt5_sq

lemma tpR0_eq : sPent0 = √2 * tpR0 := by
  have hc20 : cos (π / 20) ^ 2 = (1 + cos (π / 10)) / 2 := by
    rw [cos_sq, show 2 * (π / 20) = π / 10 by ring]; ring
  have hc20p : 0 < cos (π / 20) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hp := phi_pos
  have hr0 : 0 < tpR0 := by linarith [tpR0_bounds.1]
  have hX : phi * cos (π / 20) * (√2 * tpR0) = 1 := by
    have hpos : 0 ≤ phi * cos (π / 20) * (√2 * tpR0) := by positivity
    refine (pow_left_inj₀ hpos zero_le_one two_ne_zero).1 ?_
    rw [one_pow, mul_pow, mul_pow, mul_pow, hc20, sqrt2_sq]
    unfold tpR0; rw [tpU_eq]; unfold phi
    linear_combination ((4 * √5 ^ 2 * cos (π / 10) ^ 3 - 3 * √5 ^ 2 * cos (π / 10) + √5 ^ 2
      - 8 * √5 * cos (π / 10) ^ 2 - 4 * √5 * cos (π / 10) + 4 * √5 + 12 * cos (π / 10) ^ 3
      - 8 * cos (π / 10) ^ 2 - 9 * cos (π / 10) + 7) / 16) * sqrt5_sq
      + (-2 * (√5 - 2 * cos (π / 10) + 1)) * cos_pi_div_ten_sq
  unfold sPent0
  rw [div_eq_iff (by positivity)]
  linarith

/-- **Tilted pentagon family** (Sec. 8, line 2024): every side in `(s₀, s_max]` occurs. -/
theorem tiltedPentagonFamily : Claim.tiltedPentagonFamily := by
  rintro s ⟨hs0, hs1⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [tpR0_eq] at hs0
  rw [← tpRmax_eq] at hs1
  have hr0 : tpR0 < s / √2 := by rw [lt_div_iff₀ h2]; linarith
  have hr1 : s / √2 ≤ tpRmax := by rw [div_le_iff₀ h2]; linarith
  obtain ⟨hr, hz, -, -⟩ := tp_range hr0 hr1
  refine ⟨tpPoly (s / √2) hr hz, tpPoly_inscribed hr0 hr1 hr hz, ?_⟩
  rw [tpPoly_side]; field_simp

end NgonsOnCube
