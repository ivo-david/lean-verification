import NgonsOnCube.Statements

/-!
# Constants of the diagonal-width lemma

Appendix `app:decagonwidth` (paper lines 3186–3203) uses `a = π/10`, `c = cos a`,
`C = cos 2a`, `S = sin 2a` and
`w₀ = τ/c`, `k₀ = (√2 τ − C)/S`.
This file proves the relations among them that the proof needs, in particular
`w₀² + k₀² = 1` (`k0_sq_add_w0_sq`), and numerical bounds.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

lemma sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma b2 : 1.4142135 < √2 ∧ √2 < 1.4142136 := by
  constructor <;> nlinarith [sq2, Real.sqrt_nonneg 2]
lemma b3 : 1.7320508 < √3 ∧ √3 < 1.7320509 := by
  constructor <;> nlinarith [sq3, Real.sqrt_nonneg 3]
lemma b5 : 2.2360679 < √5 ∧ √5 < 2.236068 := by
  constructor <;> nlinarith [sq5, Real.sqrt_nonneg 5]

lemma den_pos : 0 < 3 + √5 - 2 * √3 := by
  obtain ⟨_, h⟩ := b3; obtain ⟨h', _⟩ := b5; linarith

/-- `τ = (6√2 − √6 + 4√10 + 3√30)/44`, with `√6 = √2√3` etc. -/
lemma tau_closed :
    44 * tau = 6 * √2 - √2 * √3 + 4 * √2 * √5 + 3 * √2 * √3 * √5 := by
  have hD := den_pos
  have h : (6 * √2 - √2 * √3 + 4 * √2 * √5 + 3 * √2 * √3 * √5) * (3 + √5 - 2 * √3)
      = 44 * √2 := by
    linear_combination (-2 * √2 * (3 * √5 - 1)) * sq3 + (√2 * (3 * √3 + 4)) * sq5
  unfold tau
  rw [mul_div_assoc', div_eq_iff hD.ne']
  linarith

lemma tau_bounds : 0.798104 < tau ∧ tau < 0.798105 := by
  have ht := tau_closed
  obtain ⟨r1, r2⟩ := b2; obtain ⟨a1, a2⟩ := b3; obtain ⟨c1, c2⟩ := b5
  have hra : 2.4494897 < √2 * √3 ∧ √2 * √3 < 2.4494898 := by
    have h : (√2 * √3) ^ 2 = 6 := by rw [mul_pow, sq2, sq3]; norm_num
    constructor <;> nlinarith [mul_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))
      (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))]
  have hrb : 3.1622776 < √2 * √5 ∧ √2 * √5 < 3.1622777 := by
    have h : (√2 * √5) ^ 2 = 10 := by rw [mul_pow, sq2, sq5]; norm_num
    constructor <;> nlinarith [mul_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))
      (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5))]
  have hrab : 5.4772255 < √2 * √3 * √5 ∧ √2 * √3 * √5 < 5.4772256 := by
    have h : (√2 * √3 * √5) ^ 2 = 30 := by rw [mul_pow, mul_pow, sq2, sq3, sq5]; norm_num
    have hp : 0 < √2 * √3 * √5 := by positivity
    constructor <;> nlinarith
  have e1 : 4 * √2 * √5 = 4 * (√2 * √5) := by ring
  constructor <;> nlinarith

/-- `sin 18° = (√5 − 1)/4`. -/
lemma sin_pi_div_ten : sin (π / 10) = (√5 - 1) / 4 := by
  have h2 : cos (π / 5) = 1 - 2 * sin (π / 10) ^ 2 := by
    rw [show π / 5 = 2 * (π / 10) by ring, Real.cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (π / 10)]
  rw [cos_pi_div_five] at h2
  have hpos : 0 < sin (π / 10) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  obtain ⟨c1, _⟩ := b5
  have hp2 : 0 < (√5 - 1) / 4 := by linarith
  have hsq : (sin (π / 10) - (√5 - 1) / 4) * (sin (π / 10) + (√5 - 1) / 4) = 0 := by
    linear_combination ((1:ℝ)/2) * h2 + (-(1:ℝ)/16) * sq5
  rcases mul_eq_zero.1 hsq with h | h
  · linarith
  · linarith

lemma cos_pi_div_ten_sq : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
  have h := cos_sq (π / 10)
  rw [show 2 * (π / 10) = π / 5 by ring, cos_pi_div_five] at h
  linarith

lemma cos_pi_div_ten_pos : 0 < cos (π / 10) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma sin_pi_div_five_eq : sin (π / 5) = 2 * sin (π / 10) * cos (π / 10) := by
  rw [show π / 5 = 2 * (π / 10) by ring, sin_two_mul]

lemma sin_pi_div_five_sq : sin (π / 5) ^ 2 = (5 - √5) / 8 := by
  have h := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at h
  nlinarith [sq5]

lemma sin_pi_div_five_pos : 0 < sin (π / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- Shorthand values: `s = sin 18°`, `c = cos 18°`, `C = cos 36°`, `S = sin 36°`. -/
lemma s_rel : 4 * sin (π / 10) ^ 2 + 2 * sin (π / 10) = 1 := by
  rw [sin_pi_div_ten]; nlinarith [sq5]

lemma C_eq_s : cos (π / 5) = 1 - 2 * sin (π / 10) ^ 2 := by
  rw [show π / 5 = 2 * (π / 10) by ring, Real.cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (π / 10)]

lemma c_sq_eq_s : cos (π / 10) ^ 2 = 1 - sin (π / 10) ^ 2 := by
  nlinarith [sin_sq_add_cos_sq (π / 10)]

lemma s_bounds : 0.309016 < sin (π / 10) ∧ sin (π / 10) < 0.309017 := by
  rw [sin_pi_div_ten]; obtain ⟨c1, c2⟩ := b5; constructor <;> linarith

lemma c_bounds : 0.951056 < cos (π / 10) ∧ cos (π / 10) < 0.951057 := by
  have h := cos_pi_div_ten_sq
  have hp := cos_pi_div_ten_pos
  obtain ⟨c1, c2⟩ := b5
  constructor <;> nlinarith

lemma C_bounds : 0.809016 < cos (π / 5) ∧ cos (π / 5) < 0.809018 := by
  rw [cos_pi_div_five]; obtain ⟨c1, c2⟩ := b5; constructor <;> linarith

lemma S_bounds : 0.587785 < sin (π / 5) ∧ sin (π / 5) < 0.587786 := by
  have h := sin_pi_div_five_sq
  have hp := sin_pi_div_five_pos
  obtain ⟨c1, c2⟩ := b5
  constructor <;> nlinarith

/-- `w₀ = τ / cos 18°` (line 3195). -/
def w0 : ℝ := tau / cos (π / 10)

/-- `k₀ = (√2 τ − cos 36°) / sin 36°` (line 3196). -/
def k0 : ℝ := (√2 * tau - cos (π / 5)) / sin (π / 5)

lemma w0_mul : w0 * cos (π / 10) = tau := by
  unfold w0; field_simp [cos_pi_div_ten_pos.ne']

lemma k0_mul : k0 * sin (π / 5) = √2 * tau - cos (π / 5) := by
  unfold k0; field_simp [sin_pi_div_five_pos.ne']

/-- `w₀² + k₀² = 1` (equation `eq:app-decagon-constants`, line 3200). -/
theorem k0_sq_add_w0_sq : k0 ^ 2 + w0 ^ 2 = 1 := by
  have ht := tau_closed
  have hS := sin_pi_div_five_pos.ne'
  have hc := cos_pi_div_ten_pos.ne'
  unfold k0 w0
  rw [div_pow, div_pow, sin_pi_div_five_sq, cos_pi_div_ten_sq, cos_pi_div_five]
  have h8 : (5 - √5) / 8 ≠ 0 := by obtain ⟨_, c2⟩ := b5; intro h; linarith
  have h8' : (5 + √5) / 8 ≠ 0 := by positivity
  rw [div_add_div _ _ h8 h8', div_eq_one_iff_eq (mul_ne_zero h8 h8')]
  have hr := sq2; have ha := sq3; have hb := sq5
  linear_combination ((3*√3*√5^2*√2^3 - 3*√3*√5^2*√2 + 14*√3*√5*√2^3 + 16*√3*√5*√2 - 5*√3*√2^3 - 5*√3*√2 + 4*√5^2*√2^3 - 26*√5^2*√2 + 26*√5*√2^3 + 44*√5*√2^2*tau - 118*√5*√2 - 44*√5*tau + 30*√2^3 + 220*√2^2*tau - 80*√2 + 220*tau)/15488) * ht + ((3*√3*√5 - √3 + 4*√5 + 6)*(3*√3*√5^2*√2^2 + 3*√3*√5^2 + 14*√3*√5*√2^2 + 44*√3*√5 - 5*√3*√2^2 - 15*√3 + 4*√5^2*√2^2 - 18*√5^2 + 26*√5*√2^2 - 66*√5 + 30*√2^2 - 20)/15488) * hr + ((√5 + 15)*(3*√5 - 1)^2/7744) * ha + (-(84*√3*√5 - 28*√3 - 31*√5 - 1119)/15488) * hb

lemma w0_bounds : 0.83917 < w0 ∧ w0 < 0.83918 := by
  have h := w0_mul
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨c1, c2⟩ := c_bounds
  have hw : 0 < w0 := by unfold w0; exact div_pos (by linarith) cos_pi_div_ten_pos
  constructor <;> nlinarith

lemma k0_bounds : 0.54385 < k0 ∧ k0 < 0.54387 := by
  have h := k0_mul
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨c1, c2⟩ := C_bounds
  obtain ⟨d1, d2⟩ := S_bounds
  obtain ⟨r1, r2⟩ := b2
  constructor <;> nlinarith

end Width
end NgonsOnCube
