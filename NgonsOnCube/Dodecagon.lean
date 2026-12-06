import NgonsOnCube.Rigid

/-!
# The dodecagon (proposition at line 372; Table 1, `n = 12`)

*Uniqueness.* Twelve vertices, at most two per face (`card_face_le_two`), so every face
holds exactly two (the paper's pigeonhole, line 381). On each axis both faces then hold an
edge, so `2 Mᵢ cos(π/12) = 1` (`amp_of_two_two`), and `∑ Mᵢ² = 2R²` fixes `R`.
This determines the side length directly from the face contacts.

*Existence* (doubling the central hexagon, line 343): `triPoly` with centre
`(½, ½, ½)`. Edges `{V₀,V₁}`, `{V₄,V₅}`, `{V₈,V₉}` lie on `x = 0`, `y = 0`, `z = 0`, and
`{V₆,V₇}`, `{V₁₀,V₁₁}`, `{V₂,V₃}` on `x = 1`, `y = 1`, `z = 1`.
-/

noncomputable section

open Real

namespace NgonsOnCube

lemma cos_pi_div_twelve_pos : 0 < cos (π / 12) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma sqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sDodec_pos : 0 < sDodec := by
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h3 : (3 : ℝ) / 2 < √3 := by nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
  have h2 : 0 < √2 := by positivity
  unfold sDodec
  rw [h6]
  nlinarith

/-- If `8 R² cos²(π/12) = 3` then the side is `(2√6 − 3√2)/2`. -/
lemma dodecagon_side_of {P : RegPoly 12} (h : 8 * P.R ^ 2 * cos (π / 12) ^ 2 = 3) :
    P.side = sDodec := by
  have hC : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
    rw [cos_sq, show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six]; ring
  have hs2 : sin (π / 12) ^ 2 = (2 - √3) / 4 := by rw [sin_sq, hC]; ring
  rw [hC] at h
  have hR2 : P.R ^ 2 = 3 * (2 - √3) / 2 := by
    linear_combination ((2 - √3) / 2) * h + P.R ^ 2 * sqrt3_sq
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : P.side ^ 2 = sDodec ^ 2 := by
    unfold RegPoly.side sDodec
    rw [show ((12 : ℕ) : ℝ) = 12 by norm_num, mul_pow, mul_pow, hs2, hR2, div_pow, h6]
    linear_combination (-1 / 2) * sqrt3_sq - ((2 * √3 - 3) ^ 2 / 4) * sqrt2_sq
  exact (pow_left_inj₀ (side_pos (by norm_num) P).le sDodec_pos.le two_ne_zero).1 hsq

/-- **Uniqueness** of the dodecagon side (line 372). -/
theorem dodecagonUnique : Claim.dodecagonUnique := by
  rintro s ⟨P, hP, rfl⟩
  simp only [Set.mem_singleton_iff]
  have hn : 0 < 12 := by norm_num
  have h := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at h
  have a0 := card_face_le_two hn hP 0 (Or.inl rfl)
  have a1 := card_face_le_two hn hP 1 (Or.inl rfl)
  have a2 := card_face_le_two hn hP 2 (Or.inl rfl)
  have b0 := card_face_le_two hn hP 0 (Or.inr rfl)
  have b1 := card_face_le_two hn hP 1 (Or.inr rfl)
  have b2 := card_face_le_two hn hP 2 (Or.inr rfl)
  have m0 := amp_of_two_two hn hP 0 (by omega) (by omega)
  have m1 := amp_of_two_two hn hP 1 (by omega) (by omega)
  have m2 := amp_of_two_two hn hP 2 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at m0 m1 m2
  have sq : ∀ i : Fin 3, 2 * √(P.a i ^ 2 + P.b i ^ 2) * cos (π / 12) = 1 →
      4 * (P.a i ^ 2 + P.b i ^ 2) * cos (π / 12) ^ 2 = 1 := by
    intro i hi
    have := congrArg (· ^ 2) hi
    simp only [mul_pow, one_pow] at this
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at this
    linarith
  have s0 := sq 0 m0
  have s1 := sq 1 m1
  have s2 := sq 2 m2
  apply dodecagon_side_of
  linear_combination (-4 * cos (π / 12) ^ 2) * P.sum_sq_coeffs + s0 + s1 + s2

/-! ### The explicit dodecagon -/

/-- Amplitude `1/(2 cos(π/12))`. -/
def dodM : ℝ := 1 / (2 * cos (π / 12))

lemma dodM_pos : 0 < dodM := by
  have := cos_pi_div_twelve_pos; unfold dodM; positivity

lemma dodM_mul : 2 * dodM * cos (π / 12) = 1 := by
  have := cos_pi_div_twelve_pos; unfold dodM; field_simp

/-- The dodecagon obtained by doubling the central hexagon (Figure `fig:hexdoubling`). -/
def dodecagonPoly : RegPoly 12 := triPoly 12 dodM (1 / 2) (1 / 2) dodM_pos

lemma dodecagonPoly_vertex (j : ℤ) (i : Fin 3) :
    dodecagonPoly.vertex j i
      = 1 / 2 - dodM * cos (2 * π * ((j : ℝ) - (1 / 2 + 4 * (i : ℕ))) / 12) := by
  rw [dodecagonPoly, triPoly_vertex (by norm_num)]
  norm_num

lemma dodecagonPoly_val0 {j : ℤ} {i : Fin 3}
    (h : (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = 1 / 2 ∨ (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = -(1 / 2)) :
    dodecagonPoly.vertex j i = 0 := by
  rw [dodecagonPoly_vertex]
  have := dodM_mul
  rcases h with h | h <;> rw [h]
  · rw [show 2 * π * (1 / 2) / 12 = π / 12 by ring]; linarith
  · rw [show 2 * π * -(1 / 2) / 12 = -(π / 12) by ring, cos_neg]; linarith

lemma dodecagonPoly_val1 {j : ℤ} {i : Fin 3}
    (h : (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = 11 / 2 ∨ (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = 13 / 2 ∨
      (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = -(11 / 2) ∨ (j : ℝ) - (1 / 2 + 4 * (i : ℕ)) = -(13 / 2)) :
    dodecagonPoly.vertex j i = 1 := by
  rw [dodecagonPoly_vertex]
  have := dodM_mul
  rcases h with h | h | h | h <;> rw [h]
  · rw [show 2 * π * (11 / 2) / 12 = π - π / 12 by ring, cos_pi_sub]; linarith
  · rw [show 2 * π * (13 / 2) / 12 = π / 12 + π by ring, cos_add_pi]; linarith
  · rw [show 2 * π * -(11 / 2) / 12 = -(π - π / 12) by ring, cos_neg, cos_pi_sub]; linarith
  · rw [show 2 * π * -(13 / 2) / 12 = -(π / 12 + π) by ring, cos_neg, cos_add_pi]; linarith

lemma dodecagonPoly_inCube (j : ℤ) : InCube (dodecagonPoly.vertex j) := by
  intro i
  rw [dodecagonPoly_vertex]
  have hM := dodM_pos
  have hmul := dodM_mul
  set t : ℝ := (j : ℝ) - (1 / 2 + 4 * (i : ℕ))
  constructor
  · have := cos_le_of_half (n := 12) (by norm_num) (t := t) (k := j - 4 * (i : ℕ) - 1)
      (by simp only [t]; push_cast; ring)
    simp only [Nat.cast_ofNat] at this
    nlinarith
  · have h1 := cos_le_of_half (n := 12) (by norm_num) (t := t - 6) (k := j - 4 * (i : ℕ) - 7)
      (by simp only [t]; push_cast; ring)
    simp only [Nat.cast_ofNat] at h1
    have e : cos (2 * π * t / 12) = -cos (2 * π * (t - 6) / 12) := by
      rw [show 2 * π * (t - 6) / 12 = 2 * π * t / 12 - π by ring, cos_sub_pi, neg_neg]
    rw [e]
    nlinarith

theorem dodecagonPoly_inscribed : Inscribed dodecagonPoly := by
  apply inscribed_of (by norm_num) dodecagonPoly (fun j _ _ => dodecagonPoly_inCube j)
  · intro j hj0 hj12
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨0, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨2, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
    · exact ⟨2, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
    · exact ⟨1, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨1, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨0, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
    · exact ⟨0, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
    · exact ⟨2, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨2, Or.inl (dodecagonPoly_val0 (by norm_num))⟩
    · exact ⟨1, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
    · exact ⟨1, Or.inr (dodecagonPoly_val1 (by norm_num))⟩
  · intro i
    fin_cases i
    · exact ⟨0, 6, by
        rw [dodecagonPoly_val0 (by norm_num), dodecagonPoly_val1 (by norm_num)]; norm_num⟩
    · exact ⟨4, 10, by
        rw [dodecagonPoly_val0 (by norm_num), dodecagonPoly_val1 (by norm_num)]; norm_num⟩
    · exact ⟨8, 2, by
        rw [dodecagonPoly_val0 (by norm_num), dodecagonPoly_val1 (by norm_num)]; norm_num⟩

theorem dodecagonPoly_side : dodecagonPoly.side = sDodec := by
  apply dodecagon_side_of
  rw [dodecagonPoly, triPoly_R_sq]
  have := dodM_mul
  linear_combination (3 * (2 * dodM * cos (π / 12)) + 3) * this

theorem dodecagon_mem : sDodec ∈ SideLengths 12 :=
  ⟨dodecagonPoly, dodecagonPoly_inscribed, dodecagonPoly_side⟩

/-- **Table 1, `n = 12`.** -/
theorem table12 : Claim.table12 := by
  ext s
  constructor
  · exact fun hs => dodecagonUnique hs
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    exact hs ▸ dodecagon_mem

end NgonsOnCube
