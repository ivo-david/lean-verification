import NgonsOnCube.Constants

/-!
# The parallel pentagon family (Sec. 6, appendix `app:parallel-pentagon`)

The paper's points (lines 2912–2919), with `φ = (1+√5)/2` and `q = √(2+√5)`:
`P₀ = (0, 1/q, 1/q)`, `P₁ = (2−φ, φ/q, 0)`, `P₂ = (1, 1/q, 0)`, `P₃ = (1, 0, 1/q)`,
`P₄ = (2−φ, 0, φ/q)`. Here `1/q` is written `pIq = √(√5 − 2)` (`pIq_eq`).

We exhibit them as a regular pentagon `C + cos(2πj/5) A + sin(2πj/5) B`, with `C` the
centroid, `A = P₀ − C` and `B` perpendicular to `A` along `(0, 1, −1)`. The scaled copies
`t Pⱼ`, `0 < t ≤ 1`, give every side in `(0, √(2√5 − 4)]` (`parallelPentagonFamily`).
The side is computed as the distance `|P₁ − P₀|` (`RegPoly.eDist_vertex_succ`).

`linear_combination` certificates come from `tools/lc.py`, in the variables
`pS = sin(2π/5)`, `pIq` and `√5`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Trigonometric values at fifths of a turn -/

/-- `sin(2π/5)`. -/
def pS : ℝ := sin (2 * π / 5)

lemma cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination (1 / 8) * sqrt5_sq

lemma pS_sq : pS ^ 2 = (10 + 2 * √5) / 16 := by
  unfold pS
  rw [sin_sq, cos_two_pi_div_five]
  linear_combination (-1 / 16) * sqrt5_sq

lemma sin_pi_div_five_eq : sin (π / 5) = pS * (√5 - 1) / 2 := by
  rw [show π / 5 = π - 2 * (2 * π / 5) by ring, sin_pi_sub, sin_two_mul, cos_two_pi_div_five]
  unfold pS; ring

lemma cs5_1 : cos (RegPoly.angle 5 1) = (√5 - 1) / 4 ∧ sin (RegPoly.angle 5 1) = pS := by
  have e : RegPoly.angle 5 1 = 2 * π / 5 := by unfold RegPoly.angle; push_cast; ring
  rw [e]; exact ⟨cos_two_pi_div_five, rfl⟩

lemma cs5_2 : cos (RegPoly.angle 5 2) = -((1 + √5) / 4) ∧
    sin (RegPoly.angle 5 2) = pS * (√5 - 1) / 2 := by
  have e : RegPoly.angle 5 2 = π - π / 5 := by unfold RegPoly.angle; push_cast; ring
  rw [e, cos_pi_sub, sin_pi_sub, cos_pi_div_five, sin_pi_div_five_eq]; exact ⟨rfl, rfl⟩

lemma cs5_3 : cos (RegPoly.angle 5 3) = -((1 + √5) / 4) ∧
    sin (RegPoly.angle 5 3) = -(pS * (√5 - 1) / 2) := by
  have e : RegPoly.angle 5 3 = π / 5 + π := by unfold RegPoly.angle; push_cast; ring
  rw [e, cos_add_pi, sin_add_pi, cos_pi_div_five, sin_pi_div_five_eq]; exact ⟨rfl, rfl⟩

lemma cs5_4 : cos (RegPoly.angle 5 4) = (√5 - 1) / 4 ∧ sin (RegPoly.angle 5 4) = -pS := by
  have e : RegPoly.angle 5 4 = -(2 * π / 5) + 2 * π := by unfold RegPoly.angle; push_cast; ring
  rw [e, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg, cos_two_pi_div_five]; exact ⟨rfl, rfl⟩

lemma cs5_0 : cos (RegPoly.angle 5 0) = 1 ∧ sin (RegPoly.angle 5 0) = 0 := by
  simp [RegPoly.angle]

/-! ### The points `Pⱼ` -/

/-- `1/q = √(√5 − 2)`, where `q = √(2 + √5)`. -/
def pIq : ℝ := √(√5 - 2)

lemma sqrt5_gt_two : 2 < √5 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma pIq_sq : pIq ^ 2 = √5 - 2 := Real.sq_sqrt (by linarith [sqrt5_gt_two])

lemma pIq_eq : 1 / √(2 + √5) = pIq := by
  have h1 : 0 < √(2 + √5) := Real.sqrt_pos.2 (by positivity)
  have h2 : pIq * √(2 + √5) = 1 := by
    unfold pIq
    rw [← Real.sqrt_mul (by linarith [sqrt5_gt_two])]
    rw [show (√5 - 2) * (2 + √5) = √5 ^ 2 - 4 by ring, sqrt5_sq]; norm_num
  field_simp; linarith

lemma pIq_bounds : 0.485 < pIq ∧ pIq < 0.487 := by
  obtain ⟨b1, b2⟩ := sqrt5_bounds
  have h := pIq_sq
  have h0 : 0 ≤ pIq := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- The paper's pentagon `P₀, …, P₄` (line 2916). -/
def pentP (j : ℕ) : Pt :=
  match j with
  | 0 => ![0, pIq, pIq]
  | 1 => ![(3 - √5) / 2, (1 + √5) / 2 * pIq, 0]
  | 2 => ![1, pIq, 0]
  | 3 => ![1, 0, pIq]
  | _ => ![(3 - √5) / 2, 0, (1 + √5) / 2 * pIq]

/-- Centroid `C`. -/
def pentC : Pt := ![1 - √5 / 5, pIq * (√5 + 5) / 10, pIq * (√5 + 5) / 10]
/-- `A = P₀ − C`. -/
def pentA : Pt := ![√5 / 5 - 1, pIq * (5 - √5) / 10, pIq * (5 - √5) / 10]
/-- `β = (P₁ − P₄)_y / (2 sin 72°)`, written without division. -/
def pentBeta : ℝ := (1 + √5) / 2 * pIq * pS * (5 - √5) / 5
/-- `B`, perpendicular to `A`. -/
def pentB : Pt := ![0, pentBeta, -pentBeta]

lemma pentA_sq : dot pentA pentA = 3 * √5 / 5 - 1 := by
  simp only [dot, pentA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((pIq ^ 2 - 8) / 50) * sqrt5_sq + (-(√5 - 3) / 5) * pIq_sq

lemma pentB_sq : dot pentB pentB = 3 * √5 / 5 - 1 := by
  simp only [dot, pentB, pentBeta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((pS ^ 2 * pIq ^ 2 * √5 ^ 2 - 8 * pS ^ 2 * pIq ^ 2 * √5
    + 11 * pS ^ 2 * pIq ^ 2 + 10) / 50) * sqrt5_sq + (8 * pS ^ 2 / 5) * pIq_sq
    + (8 * (√5 - 2) / 5) * pS_sq

lemma pentAB : dot pentA pentB = 0 := by
  simp only [dot, pentA, pentB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- The base pentagon: `C + cos(2πj/5) A + sin(2πj/5) B = Pⱼ`. -/
lemma pent_base (j : ℕ) (hj : j < 5) (k : Fin 3) :
    pentC k + cos (RegPoly.angle 5 j) * pentA k + sin (RegPoly.angle 5 j) * pentB k
      = pentP j k := by
  interval_cases j
  · rw [show ((0 : ℕ) : ℤ) = 0 by rfl, cs5_0.1, cs5_0.2]
    fin_cases k <;> simp [pentC, pentA, pentB, pentP] <;> ring
  · rw [show ((1 : ℕ) : ℤ) = 1 by rfl, cs5_1.1, cs5_1.2]
    fin_cases k <;>
      simp only [pentC, pentA, pentB, pentBeta, pentP, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · linear_combination (1 / 20) * sqrt5_sq
    · linear_combination (-pIq * (2 * pS - 1) * (2 * pS + 1) / 40) * sqrt5_sq
        + (2 * pIq * √5 / 5) * pS_sq
    · linear_combination (pIq * (4 * pS ^ 2 - 3) / 40) * sqrt5_sq + (-2 * pIq * √5 / 5) * pS_sq
  · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, cs5_2.1, cs5_2.2]
    fin_cases k <;>
      simp only [pentC, pentA, pentB, pentBeta, pentP, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · linear_combination (-1 / 20) * sqrt5_sq
    · linear_combination (-pS ^ 2 * pIq * (√5 - 5) / 20) * sqrt5_sq
        + (-pIq * (√5 - 5) / 5) * pS_sq
    · linear_combination (pIq * (pS ^ 2 * √5 - 5 * pS ^ 2 + 1) / 20) * sqrt5_sq
        + (pIq * (√5 - 5) / 5) * pS_sq
  · rw [show ((3 : ℕ) : ℤ) = 3 by rfl, cs5_3.1, cs5_3.2]
    fin_cases k <;>
      simp only [pentC, pentA, pentB, pentBeta, pentP, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · linear_combination (-1 / 20) * sqrt5_sq
    · linear_combination (pIq * (pS ^ 2 * √5 - 5 * pS ^ 2 + 1) / 20) * sqrt5_sq
        + (pIq * (√5 - 5) / 5) * pS_sq
    · linear_combination (-pS ^ 2 * pIq * (√5 - 5) / 20) * sqrt5_sq
        + (-pIq * (√5 - 5) / 5) * pS_sq
  · rw [show ((4 : ℕ) : ℤ) = 4 by rfl, cs5_4.1, cs5_4.2]
    fin_cases k <;>
      simp only [pentC, pentA, pentB, pentBeta, pentP, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · linear_combination (1 / 20) * sqrt5_sq
    · linear_combination (pIq * (4 * pS ^ 2 - 3) / 40) * sqrt5_sq + (-2 * pIq * √5 / 5) * pS_sq
    · linear_combination (-pIq * (2 * pS - 1) * (2 * pS + 1) / 40) * sqrt5_sq
        + (2 * pIq * √5 / 5) * pS_sq

/-! ### The family `t Pⱼ`, `0 < t ≤ 1` -/

lemma dot_smul_smul (t : ℝ) (u v : Pt) : dot (t • u) (t • v) = t ^ 2 * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- Circumradius of the base pentagon. -/
def pentR : ℝ := √(3 * √5 / 5 - 1)

lemma pentR_arg_pos : 0 < 3 * √5 / 5 - 1 := by linarith [sqrt5_bounds.1]
lemma pentR_pos : 0 < pentR := Real.sqrt_pos.2 pentR_arg_pos
lemma pentR_sq : pentR ^ 2 = 3 * √5 / 5 - 1 := Real.sq_sqrt pentR_arg_pos.le

/-- The pentagon `t P₀, …, t P₄` (homothety from the origin, line 2928). -/
def pentParPoly (t : ℝ) (ht : 0 < t) : RegPoly 5 :=
  RegPoly.ofFrame 5 (t • pentC) (t • pentA) (t • pentB) (t * pentR)
    (mul_pos ht pentR_pos)
    (by rw [dot_smul_smul, pentA_sq, mul_pow, pentR_sq])
    (by rw [dot_smul_smul, pentB_sq, mul_pow, pentR_sq])
    (by rw [dot_smul_smul, pentAB, mul_zero]) 0

lemma pentParPoly_vertex (t : ℝ) (ht : 0 < t) (j : ℕ) (hj : j < 5) (k : Fin 3) :
    (pentParPoly t ht).vertex j k = t * pentP j k := by
  rw [pentParPoly, RegPoly.ofFrame_vertex, add_zero, ← pent_base j hj k]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma pentP_bounds (j : ℕ) (hj : j < 5) (k : Fin 3) : 0 ≤ pentP j k ∧ pentP j k ≤ 1 := by
  obtain ⟨b1, b2⟩ := sqrt5_bounds
  obtain ⟨q1, q2⟩ := pIq_bounds
  interval_cases j <;> fin_cases k <;> simp [pentP] <;> constructor <;> nlinarith

lemma pentParPoly_inscribed (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    Inscribed (pentParPoly t ht) := by
  have V := pentParPoly_vertex t ht
  obtain ⟨q1, q2⟩ := pIq_bounds
  have cases5 : ∀ j : ℤ, 0 ≤ j → j < 5 → ∃ m : ℕ, m < 5 ∧ j = m := fun j h0 h5 =>
    ⟨j.toNat, by omega, by omega⟩
  apply inscribed_of' (by norm_num)
  · intro j h0 h5 k
    obtain ⟨m, hm, rfl⟩ := cases5 j h0 h5
    rw [V m hm k]
    obtain ⟨p0, p1⟩ := pentP_bounds m hm k
    constructor <;> nlinarith
  · intro j h0 h5
    obtain ⟨m, hm, rfl⟩ := cases5 j h0 h5
    interval_cases m
    · exact ⟨0, Or.inl (by rw [V 0 (by norm_num)]; simp [pentP])⟩
    · exact ⟨2, Or.inl (by rw [V 1 (by norm_num)]; simp [pentP])⟩
    · exact ⟨2, Or.inl (by rw [V 2 (by norm_num)]; simp [pentP])⟩
    · exact ⟨1, Or.inl (by rw [V 3 (by norm_num)]; simp [pentP])⟩
    · exact ⟨1, Or.inl (by rw [V 4 (by norm_num)]; simp [pentP])⟩
  · intro k v hv
    have V0 := fun k => V 0 (by norm_num) k
    have V1 := fun k => V 1 (by norm_num) k
    have V2 := fun k => V 2 (by norm_num) k
    have V3 := fun k => V 3 (by norm_num) k
    push_cast at V0 V1 V2 V3
    fin_cases k <;> rcases hv with rfl | rfl
    · exact ⟨2, by rw [V2]; simp [pentP]; exact ht.ne'⟩
    · exact ⟨0, by rw [V0]; simp [pentP]⟩
    · exact ⟨0, by rw [V0]; simp [pentP]; constructor <;> nlinarith⟩
    · exact ⟨3, by rw [V3]; simp [pentP]⟩
    · exact ⟨0, by rw [V0]; simp [pentP]; constructor <;> nlinarith⟩
    · exact ⟨1, by rw [V1]; simp [pentP]⟩

lemma sPentPar_pos : 0 < sPentPar :=
  Real.sqrt_pos.2 (by linarith [sqrt5_bounds.1])

lemma pentParPoly_side (t : ℝ) (ht : 0 < t) : (pentParPoly t ht).side = t * sPentPar := by
  rw [← RegPoly.eDist_vertex_succ _ (by norm_num) 0]
  have V0 := fun k => pentParPoly_vertex t ht 0 (by norm_num) k
  have V1 := fun k => pentParPoly_vertex t ht 1 (by norm_num) k
  push_cast at V0 V1
  unfold eDist sqDist dot sPentPar
  simp only [Pi.sub_apply, zero_add, V0, V1]
  simp only [pentP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (t * ((3 - √5) / 2) - t * 0) * (t * ((3 - √5) / 2) - t * 0)
      + (t * ((1 + √5) / 2 * pIq) - t * pIq) * (t * ((1 + √5) / 2 * pIq) - t * pIq)
      + (t * 0 - t * pIq) * (t * 0 - t * pIq) = t ^ 2 * (2 * √5 - 4) by
    linear_combination t ^ 2 * (((pIq - 1) * (pIq + 1) / 4) * sqrt5_sq
      + (-(√5 - 5) / 2) * pIq_sq)]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- **Parallel pentagon family** (line 984, appendix `app:parallel-pentagon`). -/
theorem parallelPentagonFamily : Claim.parallelPentagonFamily := by
  rintro s ⟨hs, hs2⟩
  have hp := sPentPar_pos
  refine ⟨pentParPoly (s / sPentPar) (by positivity),
    pentParPoly_inscribed _ _ ((div_le_one hp).2 hs2), ?_⟩
  rw [pentParPoly_side]; field_simp

end NgonsOnCube
