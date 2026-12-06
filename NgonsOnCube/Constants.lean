import NgonsOnCube.Octagon

/-!
# Closed forms of the pentagon constants (Sec. 8)

* `tau_eq` (line 2040): `√2/(3 + √5 − 2√3) = (6√2 − √6 + 4√10 + 3√30)/44`.
* `sPentMax_eq` and `sPentMax_eq_bound` (lines 2047, 2071–2074): the three printed forms of
  `s_max` agree, and `s_max = 1/(φτ)`, which is the bound in the proof of
  `thm:pentagonsizes`.
* `pentagonFamiliesOverlap` (line 2026): `1/(φ cos 9°) < √(2√5 − 4)`.

Certificates come from `tools/lc.py`. Write `a = √3`, `b = √5`, `r = √2`; then
`√6 = r a`, `√10 = r b`, `√15 = a b` and `√30 = r a b`.
-/

noncomputable section

open Real

namespace NgonsOnCube

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt_mul' (x y : ℝ) (hx : 0 ≤ x) : √(x * y) = √x * √y := Real.sqrt_mul hx y

lemma sqrt6_eq : √6 = √2 * √3 := by rw [← sqrt_mul' 2 3 (by norm_num)]; norm_num
lemma sqrt10_eq : √10 = √2 * √5 := by rw [← sqrt_mul' 2 5 (by norm_num)]; norm_num
lemma sqrt15_eq : √15 = √3 * √5 := by rw [← sqrt_mul' 3 5 (by norm_num)]; norm_num
lemma sqrt30_eq : √30 = √2 * √3 * √5 := by
  rw [← sqrt_mul' 2 3 (by norm_num), ← sqrt_mul' (2 * 3) 5 (by norm_num)]; norm_num

lemma sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.733 := by
  constructor <;> nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
lemma sqrt5_bounds : 2.236 < √5 ∧ √5 < 2.237 := by
  constructor <;> nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma tau_den_pos : 0 < 3 + √5 - 2 * √3 := by
  obtain ⟨a1, a2⟩ := sqrt3_bounds; obtain ⟨b1, b2⟩ := sqrt5_bounds; linarith

/-- Two forms of the diagonal-width constant `τ` (line 2040). -/
theorem tau_eq : tau = (6 * √2 - √6 + 4 * √10 + 3 * √30) / 44 := by
  unfold tau
  rw [div_eq_div_iff tau_den_pos.ne' (by norm_num), sqrt6_eq, sqrt10_eq, sqrt30_eq]
  linear_combination (2 * √2 * (3 * √5 - 1)) * sqrt3_sq + (-√2 * (3 * √3 + 4)) * sqrt5_sq

/-- `s_max = (1 + √3 + √5 − √15)/√2` (line 2074). -/
theorem sPentMax_eq : sPentMax = (1 + √3 + √5 - √15) / √2 := by
  unfold sPentMax
  rw [div_eq_div_iff (by norm_num) (by positivity), sqrt6_eq, sqrt10_eq, sqrt30_eq, sqrt15_eq]
  linear_combination (1 + √3 + √5 - √3 * √5) * sqrt2_sq

/-- `s_max = (3 + √5 − 2√3)/(√2 φ) = 1/(φ τ)`, the bound in the proof of
`thm:pentagonsizes` (line 2071). -/
theorem sPentMax_eq_bound :
    sPentMax = (3 + √5 - 2 * √3) / (√2 * phi) ∧ sPentMax = 1 / (phi * tau) := by
  have hphi : 0 < phi := by unfold phi; positivity
  have h1 : sPentMax = (3 + √5 - 2 * √3) / (√2 * phi) := by
    rw [sPentMax_eq, div_eq_div_iff (by positivity) (by positivity), sqrt15_eq]
    unfold phi
    linear_combination (-(√2 * (√3 - 1) / 2)) * sqrt5_sq
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold tau
  have := tau_den_pos
  field_simp

/-- The two pentagon families overlap (line 2026): `1/(φ cos 9°) < √(2√5 − 4)`. -/
theorem pentagonFamiliesOverlap : Claim.pentagonFamiliesOverlap := by
  unfold Claim.pentagonFamiliesOverlap sPent0 sPentPar phi
  obtain ⟨b1, b2⟩ := sqrt5_bounds
  have hpi := pi_lt_d2
  have hcos : 1 - (π / 20) ^ 2 / 2 ≤ cos (π / 20) := one_sub_sq_div_two_le_cos
  have hc : 0.98 < cos (π / 20) := by nlinarith [pi_pos]
  have h0 : 1 / ((1 + √5) / 2 * cos (π / 20)) < 0.64 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h1 : 0.68 < √(2 * √5 - 4) := by
    rw [show (0.68 : ℝ) = √(0.68 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt (by norm_num); nlinarith
  linarith

end NgonsOnCube
