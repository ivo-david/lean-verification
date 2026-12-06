import NgonsOnCube.WidthConst

/-!
# The comparison step of the diagonal-width proof

This is the last part of the proof of Lemma `lem:decagonwidth` (paper lines 3290–3330),
written in the coordinates of the plane of the decagon.

A frame `(U, V)` of the plane is recorded by its three rows `pᵢ = (xᵢ, yᵢ)`; orthonormality
of `U` and `V` says `∑ pᵢ pᵢᵀ = I`. Suppose a symmetric positive semidefinite `2 × 2` matrix
`S` and weights `λᵢ ≥ 0` satisfy `S pᵢ = λᵢ aᵢ`, where `aᵢ` are unit vectors. The paper's
trace inequality then becomes `∑ λᵢ ⟨fᵢ, aᵢ⟩ ≤ ∑ λᵢ ⟨pᵢ, aᵢ⟩` for every other frame `(fᵢ)`
(`compare_core`). The identity behind it is
`∑ (fᵢ − pᵢ)ᵀ S pᵢ = −½ ∑ (fᵢ − pᵢ)ᵀ S (fᵢ − pᵢ)`.

`compare_pattern` supplies the frame `(fᵢ)` of the paper's extremal orientation (the vectors
`A`, `B` of line 3311) for directions `aᵢ` with cyclic gaps `108°, 108°, 144°`. It has
`⟨fᵢ, aᵢ⟩ = τ` for all three `i`, so the inequality gives `τ ≤ max ⟨pᵢ, aᵢ⟩`.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

lemma psd_nonneg {s11 s12 s22 : ℝ} (h11 : 0 ≤ s11) (h22 : 0 ≤ s22)
    (hd : s12 ^ 2 ≤ s11 * s22) (u v : ℝ) :
    0 ≤ s11 * u ^ 2 + 2 * s12 * u * v + s22 * v ^ 2 := by
  rcases h11.lt_or_eq with h | h
  · have hm : 0 ≤ s11 * (s11 * u ^ 2 + 2 * s12 * u * v + s22 * v ^ 2) := by
      nlinarith [sq_nonneg (s11 * u + s12 * v), sq_nonneg v,
        mul_nonneg (sub_nonneg.2 hd) (sq_nonneg v)]
    by_contra hQ
    push Not at hQ
    have := mul_neg_of_pos_of_neg h hQ
    linarith
  · subst h
    have h12 : s12 = 0 := by nlinarith [sq_nonneg s12]
    subst h12
    nlinarith [mul_nonneg h22 (sq_nonneg v)]

/-- The trace inequality (paper, eq. `eq:app-decagon-trace`), in row coordinates. -/
theorem compare_core (x y fx fy ax ay l : Fin 3 → ℝ) (s11 s12 s22 m : ℝ)
    (hxx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hyy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0)
    (hfx : fx 0 ^ 2 + fx 1 ^ 2 + fx 2 ^ 2 = 1) (hfy : fy 0 ^ 2 + fy 1 ^ 2 + fy 2 ^ 2 = 1)
    (hfxy : fx 0 * fy 0 + fx 1 * fy 1 + fx 2 * fy 2 = 0)
    (h11 : 0 ≤ s11) (h22 : 0 ≤ s22) (hd : s12 ^ 2 ≤ s11 * s22)
    (hl : ∀ i, 0 ≤ l i) (hlpos : 0 < l 0 + l 1 + l 2)
    (hSx : ∀ i, s11 * x i + s12 * y i = l i * ax i)
    (hSy : ∀ i, s12 * x i + s22 * y i = l i * ay i)
    (hfa : ∀ i, fx i * ax i + fy i * ay i = tau)
    (hm : ∀ i, x i * ax i + y i * ay i ≤ m) : tau ≤ m := by
  have hQ : ∀ i, 0 ≤ s11 * (fx i - x i) ^ 2 + 2 * s12 * (fx i - x i) * (fy i - y i)
      + s22 * (fy i - y i) ^ 2 := fun i => psd_nonneg h11 h22 hd _ _
  have hB : ∀ i, fx i * (s11 * x i + s12 * y i) + fy i * (s12 * x i + s22 * y i)
      = l i * tau := by
    intro i; rw [hSx, hSy, ← hfa i]; ring
  have hP : ∀ i, x i * (s11 * x i + s12 * y i) + y i * (s12 * x i + s22 * y i)
      ≤ l i * m := by
    intro i
    rw [hSx, hSy]
    have := mul_le_mul_of_nonneg_left (hm i) (hl i)
    linarith
  have key :
      (fx 0 * (s11 * x 0 + s12 * y 0) + fy 0 * (s12 * x 0 + s22 * y 0))
      + (fx 1 * (s11 * x 1 + s12 * y 1) + fy 1 * (s12 * x 1 + s22 * y 1))
      + (fx 2 * (s11 * x 2 + s12 * y 2) + fy 2 * (s12 * x 2 + s22 * y 2))
      - ((x 0 * (s11 * x 0 + s12 * y 0) + y 0 * (s12 * x 0 + s22 * y 0))
      + (x 1 * (s11 * x 1 + s12 * y 1) + y 1 * (s12 * x 1 + s22 * y 1))
      + (x 2 * (s11 * x 2 + s12 * y 2) + y 2 * (s12 * x 2 + s22 * y 2)))
      = -(1 / 2) * ((s11 * (fx 0 - x 0) ^ 2 + 2 * s12 * (fx 0 - x 0) * (fy 0 - y 0)
          + s22 * (fy 0 - y 0) ^ 2)
        + (s11 * (fx 1 - x 1) ^ 2 + 2 * s12 * (fx 1 - x 1) * (fy 1 - y 1)
          + s22 * (fy 1 - y 1) ^ 2)
        + (s11 * (fx 2 - x 2) ^ 2 + 2 * s12 * (fx 2 - x 2) * (fy 2 - y 2)
          + s22 * (fy 2 - y 2) ^ 2)) := by
    linear_combination (s11 / 2) * hfx - (s11 / 2) * hxx + s12 * hfxy - s12 * hxy
      + (s22 / 2) * hfy - (s22 / 2) * hyy
  have h1 : tau * (l 0 + l 1 + l 2) ≤ m * (l 0 + l 1 + l 2) := by
    have := hQ 0; have := hQ 1; have := hQ 2
    have := hB 0; have := hB 1; have := hB 2
    have := hP 0; have := hP 1; have := hP 2
    nlinarith
  exact le_of_mul_le_mul_right h1 hlpos

/-! ## Trigonometric values at `18°` and `36°` -/

lemma trig_sC : sin (π / 10) * cos (π / 5) + cos (π / 10) * sin (π / 5) = cos (π / 5) := by
  have hS := sin_pi_div_five_eq; have hC := C_eq_s; have hc2 := c_sq_eq_s; have hsr := s_rel
  linear_combination (cos (π / 10)) * hS + (sin (π / 10) - 1) * hC
    + (2 * sin (π / 10)) * hc2 + (1 - sin (π / 10)) * hsr

lemma trig_cC : cos (π / 10) * cos (π / 5) - sin (π / 10) * sin (π / 5) = sin (π / 5) := by
  have hS := sin_pi_div_five_eq; have hC := C_eq_s; have hsr := s_rel
  linear_combination (-sin (π / 10) - 1) * hS + (cos (π / 10)) * hC + (-cos (π / 10)) * hsr

lemma trig_sS : sin (π / 10) * sin (π / 5) + cos (π / 10) * cos (π / 5) = cos (π / 10) := by
  have hS := sin_pi_div_five_eq; have hC := C_eq_s
  linear_combination (sin (π / 10)) * hS + (cos (π / 10)) * hC

/-! ## The extremal frame -/

/-- Coefficients of the extremal frame `fᵢ = αᵢ e + σ βᵢ e⊥` (paper line 3311),
where `e` is the middle direction and `e⊥` is `e` turned by `90°`. -/
def alpha (i : Fin 3) : ℝ :=
  match i with
  | 0 => √2 / 2 * (-cos (π / 5) + k0 * sin (π / 5))
  | 1 => √2 / 2 * (cos (π / 5) + k0 * sin (π / 5))
  | 2 => -sin (π / 5) * w0

def beta (i : Fin 3) : ℝ :=
  match i with
  | 0 => √2 / 2 * (-sin (π / 5) - k0 * cos (π / 5))
  | 1 => √2 / 2 * (sin (π / 5) - k0 * cos (π / 5))
  | 2 => cos (π / 5) * w0

lemma alpha_sq : alpha 0 ^ 2 + alpha 1 ^ 2 + alpha 2 ^ 2 = 1 := by
  simp only [alpha]
  have hq := sq2; have hk := k0_sq_add_w0_sq
  have hS := sin_pi_div_five_eq; have hC := C_eq_s; have hc2 := c_sq_eq_s
  set s := sin (π / 10); set c := cos (π / 10); set C := cos (π / 5); set S := sin (π / 5)
  linear_combination ((C^2 + S^2*k0^2)/2) * hq + (S^2) * hk + (S + 2*c*s) * hS
    + (C - 2*s^2 + 1) * hC + (4*s^2) * hc2

lemma beta_sq : beta 0 ^ 2 + beta 1 ^ 2 + beta 2 ^ 2 = 1 := by
  simp only [beta]
  have hq := sq2; have hk := k0_sq_add_w0_sq
  have hS := sin_pi_div_five_eq; have hC := C_eq_s; have hc2 := c_sq_eq_s
  set s := sin (π / 10); set c := cos (π / 10); set C := cos (π / 5); set S := sin (π / 5)
  linear_combination ((C^2*k0^2 + S^2)/2) * hq + (C^2) * hk + (S + 2*c*s) * hS
    + (C - 2*s^2 + 1) * hC + (4*s^2) * hc2

lemma alpha_beta : alpha 0 * beta 0 + alpha 1 * beta 1 + alpha 2 * beta 2 = 0 := by
  simp only [alpha, beta]
  have hq := sq2; have hk := k0_sq_add_w0_sq
  set C := cos (π / 5); set S := sin (π / 5)
  linear_combination (-C*S*(k0 - 1)*(k0 + 1)/2) * hq + (-C*S) * hk

lemma fa0 : -sin (π / 10) * alpha 0 - cos (π / 10) * beta 0 = tau := by
  simp only [alpha, beta]
  have hq := sq2; have hk0 := k0_mul; have e1 := trig_sC; have e2 := trig_cC
  set s := sin (π / 10); set c := cos (π / 10); set C := cos (π / 5); set S := sin (π / 5)
  linear_combination (√2 / 2) * e1 + (√2 * k0 / 2) * e2 + (√2 / 2) * hk0 + (tau / 2) * hq

lemma fa1 : alpha 1 = tau := by
  simp only [alpha]
  have hq := sq2; have hk0 := k0_mul
  linear_combination (√2/2) * hk0 + (tau/2) * hq

lemma fa2 : -sin (π / 10) * alpha 2 + cos (π / 10) * beta 2 = tau := by
  simp only [alpha, beta]
  have hw := w0_mul; have e3 := trig_sS
  set s := sin (π / 10); set c := cos (π / 10); set C := cos (π / 5); set S := sin (π / 5)
  linear_combination w0 * e3 + hw

/-- **Comparison with the extremal orientation.** Let `aᵢ` be unit vectors in the plane:
`a₁ = e` and `a₀, a₂ = cos 108° e ∓ σ sin 108° e⊥` with `σ = ±1`, so that the cyclic gaps
are `108°, 108°, 144°`. If a positive semidefinite `S` and weights `λᵢ ≥ 0` (not all zero)
satisfy `S pᵢ = λᵢ aᵢ` for the rows `pᵢ` of a frame, then `τ ≤ maxᵢ ⟨pᵢ, aᵢ⟩`. -/
theorem compare_pattern (x y ax ay l : Fin 3 → ℝ) (s11 s12 s22 m e1 e2 σ : ℝ)
    (hxx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hyy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0)
    (he : e1 ^ 2 + e2 ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (ha0 : ax 0 = -sin (π / 10) * e1 + σ * cos (π / 10) * e2 ∧
      ay 0 = -sin (π / 10) * e2 - σ * cos (π / 10) * e1)
    (ha1 : ax 1 = e1 ∧ ay 1 = e2)
    (ha2 : ax 2 = -sin (π / 10) * e1 - σ * cos (π / 10) * e2 ∧
      ay 2 = -sin (π / 10) * e2 + σ * cos (π / 10) * e1)
    (h11 : 0 ≤ s11) (h22 : 0 ≤ s22) (hd : s12 ^ 2 ≤ s11 * s22)
    (hl : ∀ i, 0 ≤ l i) (hlpos : 0 < l 0 + l 1 + l 2)
    (hSx : ∀ i, s11 * x i + s12 * y i = l i * ax i)
    (hSy : ∀ i, s12 * x i + s22 * y i = l i * ay i)
    (hm : ∀ i, x i * ax i + y i * ay i ≤ m) : tau ≤ m := by
  let fx : Fin 3 → ℝ := fun i => alpha i * e1 - σ * beta i * e2
  let fy : Fin 3 → ℝ := fun i => alpha i * e2 + σ * beta i * e1
  have hA := alpha_sq; have hB := beta_sq; have hAB := alpha_beta
  refine compare_core x y fx fy ax ay l s11 s12 s22 m hxx hyy hxy ?_ ?_ ?_ h11 h22 hd hl hlpos
    hSx hSy ?_ hm
  · simp only [fx]
    linear_combination e1 ^ 2 * hA + e2 ^ 2 * hB - 2 * σ * e1 * e2 * hAB
      + (beta 0 ^ 2 + beta 1 ^ 2 + beta 2 ^ 2) * e2 ^ 2 * hσ + he
  · simp only [fy]
    linear_combination e2 ^ 2 * hA + e1 ^ 2 * hB + 2 * σ * e1 * e2 * hAB
      + (beta 0 ^ 2 + beta 1 ^ 2 + beta 2 ^ 2) * e1 ^ 2 * hσ + he
  · simp only [fx, fy]
    linear_combination e1 * e2 * hA - e1 * e2 * hB + σ * (e1 ^ 2 - e2 ^ 2) * hAB
      - (beta 0 ^ 2 + beta 1 ^ 2 + beta 2 ^ 2) * e1 * e2 * hσ
  · have h0 : fx 0 * ax 0 + fy 0 * ay 0 = tau := by
      simp only [fx, fy]; rw [ha0.1, ha0.2]
      have h := fa0
      linear_combination (-sin (π / 10) * alpha 0 - cos (π / 10) * beta 0) * he
        + (- cos (π / 10) * beta 0 * (e1 ^ 2 + e2 ^ 2)) * hσ + h
    have h1 : fx 1 * ax 1 + fy 1 * ay 1 = tau := by
      simp only [fx, fy]; rw [ha1.1, ha1.2]
      have h := fa1
      linear_combination alpha 1 * he + h
    have h2 : fx 2 * ax 2 + fy 2 * ay 2 = tau := by
      simp only [fx, fy]; rw [ha2.1, ha2.2]
      have h := fa2
      linear_combination (-sin (π / 10) * alpha 2 + cos (π / 10) * beta 2) * he
        + (cos (π / 10) * beta 2 * (e1 ^ 2 + e2 ^ 2)) * hσ + h
    intro i
    fin_cases i
    exacts [h0, h1, h2]

end Width
end NgonsOnCube
