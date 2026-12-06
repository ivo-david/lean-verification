import NgonsOnCube.WidthTie

/-!
# Angles of the rows and the cyclic gaps of the maximizers

Paper lines 3247–3268 (paragraph "All coordinate maxima are unique").

Write a row as `pᵢ = rᵢ (cos φᵢ, sin φᵢ)`. Then `dval U V i j = rᵢ cos (φᵢ − jπ/5)`.
With `Kᵢ = round (φᵢ/(π/5))` and `εᵢ = φᵢ − Kᵢ π/5` we have `|εᵢ| ≤ π/10`, the value
at `Kᵢ` is at least `rᵢ cos (π/10)`, and when `|εᵢ| < π/10` every other index gives
a strictly smaller value (`dval_lt_of_ne`).

`gap`: if `−cos 36° < cos (φⱼ − φᵢ) < −sin 18°`, then `(Kⱼ − Kᵢ) mod 10 ∈ {3, 4, 6, 7}`
(gaps of `108°` or `144°`), and the rows and the maximizers have the same orientation.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

lemma polar (x y : ℝ) : ∃ φ : ℝ, x = √(x ^ 2 + y ^ 2) * cos φ ∧ y = √(x ^ 2 + y ^ 2) * sin φ := by
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · have h := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    simpa using h.symm
  · have h := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    simpa using h.symm

lemma dval_polar {U V : Pt} {i : Fin 3} {r φ : ℝ} (hU : U i = r * cos φ) (hV : V i = r * sin φ)
    (j : ℤ) : dval U V i j = r * cos (φ - j * π / 5) := by
  unfold dval; rw [hU, hV, cos_sub]; ring

lemma eps_bound (φ : ℝ) : |φ - (round (φ / (π / 5)) : ℝ) * π / 5| ≤ π / 10 := by
  have h := abs_sub_round (φ / (π / 5))
  have hp : 0 < π / 5 := by positivity
  have e : φ - (round (φ / (π / 5)) : ℝ) * π / 5
      = (π / 5) * (φ / (π / 5) - round (φ / (π / 5))) := by field_simp
  rw [e, abs_mul, abs_of_pos hp]
  calc π / 5 * |φ / (π / 5) - round (φ / (π / 5))| ≤ π / 5 * (1 / 2) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = π / 10 := by ring

lemma cos_lt_cos_tenth {x : ℝ} (h1 : π / 10 < x) (h2 : x < 19 * π / 10) :
    cos x < cos (π / 10) := by
  have hpi := pi_pos
  rcases le_or_gt x π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) h h1
  · rw [← cos_two_pi_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

lemma cos_ge_tenth {ε : ℝ} (h : |ε| ≤ π / 10) : cos (π / 10) ≤ cos ε := by
  rw [← cos_abs ε]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ε) (by linarith [pi_pos]) h

lemma cos_gt_tenth {ε : ℝ} (h : |ε| < π / 10) : cos (π / 10) < cos ε := by
  rw [← cos_abs ε]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg ε) (by linarith [pi_pos]) h

/-- Decomposition of an index difference into residue and multiple of ten. -/
lemma angle_split (a b : ℤ) (x : ℝ) :
    x + ((a - b : ℤ) : ℝ) * π / 5 = x + (((a - b) % 10 : ℤ) : ℝ) * π / 5
      + (((a - b) / 10 : ℤ) : ℝ) * (2 * π) := by
  have h := Int.emod_add_mul_ediv (a - b) 10
  have h' : (((a - b) : ℤ) : ℝ) = (((a - b) % 10 : ℤ) : ℝ) + 10 * (((a - b) / 10 : ℤ) : ℝ) := by
    exact_mod_cast h.symm
  rw [h']; ring

/-- **Unique maximizer.** -/
lemma dval_lt_of_ne {r φ : ℝ} (hr : 0 < r) (K : ℤ) (hε : |φ - K * π / 5| < π / 10)
    (j : ℤ) (hj : j % 10 ≠ K % 10) : r * cos (φ - j * π / 5) < r * cos (π / 10) := by
  apply mul_lt_mul_of_pos_left _ hr
  set ε := φ - K * π / 5
  have e : φ - j * π / 5 = ε + ((K - j : ℤ) : ℝ) * π / 5 := by simp only [ε]; push_cast; ring
  rw [e, angle_split, cos_add_int_mul_two_pi]
  set d := (K - j) % 10
  have hd0 : 1 ≤ d := by
    have : 0 ≤ d := Int.emod_nonneg _ (by norm_num)
    rcases this.lt_or_eq with h | h
    · omega
    · exfalso; apply hj; omega
  have hd1 : d ≤ 9 := by have := Int.emod_lt_of_pos (K - j) (by norm_num : (0 : ℤ) < 10); omega
  have hd0' : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hd1' : (d : ℝ) ≤ 9 := by exact_mod_cast hd1
  obtain ⟨h1, h2⟩ := abs_lt.1 hε
  apply cos_lt_cos_tenth <;> nlinarith [pi_pos]

/-- `cos (3π/5) = −sin (π/10)`. -/
lemma cos_three_fifths : cos (3 * π / 5) = -sin (π / 10) := by
  rw [show 3 * π / 5 = π / 10 + π / 2 by ring, cos_add_pi_div_two]

lemma cos_gt_neg_s {y : ℝ} (h : |y| < 3 * π / 5) : -sin (π / 10) < cos y := by
  rw [← cos_abs y, ← cos_three_fifths]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [pi_pos]) h

/-- **Cyclic gaps.** -/
lemma gap {φi φj εi εj : ℝ} {Ki Kj : ℤ} (hi : φi = Ki * π / 5 + εi) (hj : φj = Kj * π / 5 + εj)
    (hεi : |εi| < π / 10) (hεj : |εj| < π / 10)
    (hlo : -cos (π / 5) < cos (φj - φi)) (hhi : cos (φj - φi) < -sin (π / 10)) :
    ((Kj - Ki) % 10 = 3 ∨ (Kj - Ki) % 10 = 4 ∨ (Kj - Ki) % 10 = 6 ∨ (Kj - Ki) % 10 = 7) ∧
      0 < sin (φj - φi) * sin ((Kj - Ki : ℤ) * π / 5) := by
  have hpi := pi_pos
  set e := εj - εi
  have he : |e| < π / 5 := by
    have := abs_sub εj εi
    simp only [e]; linarith
  obtain ⟨he1, he2⟩ := abs_lt.1 he
  have hφ : φj - φi = e + ((Kj - Ki : ℤ) : ℝ) * π / 5 := by
    rw [hi, hj]; simp only [e]; push_cast; ring
  have hK : ((Kj - Ki : ℤ) : ℝ) * π / 5 = 0 + ((Kj - Ki : ℤ) : ℝ) * π / 5 := by ring
  rw [hφ, angle_split, cos_add_int_mul_two_pi] at hlo hhi
  rw [hφ, angle_split, sin_add_int_mul_two_pi, hK, angle_split, sin_add_int_mul_two_pi,
    zero_add]
  set D := (Kj - Ki) % 10 with hD
  have hD0 : 0 ≤ D := Int.emod_nonneg _ (by norm_num)
  have hD1 : D < 10 := Int.emod_lt_of_pos _ (by norm_num)
  interval_cases hDv : D
  · exfalso
    have := cos_gt_neg_s (y := e + ((0 : ℤ) : ℝ) * π / 5) (by
      rw [abs_lt]; push_cast; constructor <;> linarith)
    linarith
  · exfalso
    have := cos_gt_neg_s (y := e + ((1 : ℤ) : ℝ) * π / 5) (by
      rw [abs_lt]; push_cast; constructor <;> linarith)
    linarith
  · exfalso
    have := cos_gt_neg_s (y := e + ((2 : ℤ) : ℝ) * π / 5) (by
      rw [abs_lt]; push_cast; constructor <;> linarith)
    linarith
  · refine ⟨by omega, mul_pos ?_ ?_⟩
    · apply sin_pos_of_pos_of_lt_pi <;> push_cast <;> linarith
    · apply sin_pos_of_pos_of_lt_pi <;> push_cast <;> linarith
  · refine ⟨by omega, mul_pos ?_ ?_⟩
    · apply sin_pos_of_pos_of_lt_pi <;> push_cast <;> linarith
    · apply sin_pos_of_pos_of_lt_pi <;> push_cast <;> linarith
  · exfalso
    have h5 : cos (e + ((5 : ℤ) : ℝ) * π / 5) = -cos e := by
      push_cast; rw [show e + 5 * π / 5 = e + π by ring, cos_add_pi]
    have hce : cos (π / 5) < cos e := by
      rw [← cos_abs e]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith) he
    linarith
  · refine ⟨by omega, mul_pos_of_neg_of_neg ?_ ?_⟩
    · have : sin (e + ((6 : ℤ) : ℝ) * π / 5) = -sin (e + π / 5) := by
        push_cast; rw [show e + 6 * π / 5 = (e + π / 5) + π by ring, sin_add_pi]
      rw [this, neg_lt_zero]; apply sin_pos_of_pos_of_lt_pi <;> linarith
    · have : sin (((6 : ℤ) : ℝ) * π / 5) = -sin (π / 5) := by
        push_cast; rw [show 6 * π / 5 = π / 5 + π by ring, sin_add_pi]
      rw [this, neg_lt_zero]; apply sin_pos_of_pos_of_lt_pi <;> linarith
  · refine ⟨by omega, mul_pos_of_neg_of_neg ?_ ?_⟩
    · have : sin (e + ((7 : ℤ) : ℝ) * π / 5) = -sin (e + 2 * π / 5) := by
        push_cast; rw [show e + 7 * π / 5 = (e + 2 * π / 5) + π by ring, sin_add_pi]
      rw [this, neg_lt_zero]; apply sin_pos_of_pos_of_lt_pi <;> linarith
    · have : sin (((7 : ℤ) : ℝ) * π / 5) = -sin (2 * π / 5) := by
        push_cast; rw [show 7 * π / 5 = 2 * π / 5 + π by ring, sin_add_pi]
      rw [this, neg_lt_zero]; apply sin_pos_of_pos_of_lt_pi <;> linarith
  · exfalso
    have h8 : cos (e + ((8 : ℤ) : ℝ) * π / 5) = cos (e - 2 * π / 5) := by
      push_cast
      rw [show e + 8 * π / 5 = (e - 2 * π / 5) + 2 * π by ring, cos_add_two_pi]
    have := cos_gt_neg_s (y := e - 2 * π / 5) (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · exfalso
    have h9 : cos (e + ((9 : ℤ) : ℝ) * π / 5) = cos (e - π / 5) := by
      push_cast
      rw [show e + 9 * π / 5 = (e - π / 5) + 2 * π by ring, cos_add_two_pi]
    have := cos_gt_neg_s (y := e - π / 5) (by rw [abs_lt]; constructor <;> linarith)
    linarith

/-- Bounds on the normal components that place the angle between two rows strictly between
`108°` and `144°`. Here `A = nᵢ²`, `B = nⱼ²`. -/
lemma nn_bounds {A B : ℝ} (hA : k0 ^ 2 < A) (hB : k0 ^ 2 < B) (hAB : A + B < 1 - k0 ^ 2) :
    sin (π / 10) ^ 2 * ((1 - A) * (1 - B)) < A * B ∧
      A * B < cos (π / 5) ^ 2 * ((1 - A) * (1 - B)) := by
  obtain ⟨k1, k2⟩ := k0_bounds
  obtain ⟨s1, s2⟩ := s_bounds
  obtain ⟨C1, C2⟩ := C_bounds
  have hk : 0.29577 < k0 ^ 2 ∧ k0 ^ 2 < 0.29580 := by constructor <;> nlinarith
  obtain ⟨hk1, hk2⟩ := hk
  have hs : sin (π / 10) ^ 2 < 0.0955 := by nlinarith
  have hC : 0.6545 < cos (π / 5) ^ 2 := by nlinarith
  have hA1 : A < 1 := by linarith
  have hB1 : B < 1 := by linarith
  constructor
  · have h1 : (1 - A) * (1 - B) < 0.5 := by nlinarith
    have h2 : 0.0874 < A * B := by nlinarith
    have h3 : 0 < (1 - A) * (1 - B) := mul_pos (by linarith) (by linarith)
    nlinarith
  · have h1 : A * B < 0.125 := by nlinarith [sq_nonneg (A - B)]
    have h3 : 0 < (1 - A) * (1 - B) := mul_pos (by linarith) (by linarith)
    nlinarith

end Width
end NgonsOnCube
