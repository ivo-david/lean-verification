import NgonsOnCube.Rigid

/-!
# The nonagon (Theorem `thm:nonagonsizes`, line 1714)

*Uniqueness* follows the paper's proof (lines 1746–1828). Nine vertices, at most three
per pair of opposite faces (`odd_pair_card_le_three`), so each pair holds exactly three:
an edge and the opposite vertex. Then each amplitude satisfies `Mᵢ (1 + cos(π/9)) = 1`
(`amp_of_odd_three`), and `∑ Mᵢ² = 2R²` fixes `R`.

*Existence* (the paper argues by the intermediate value theorem, line 1639) is an explicit
polygon here: `triPoly` with the three coordinates `120°` apart, edges `{V₀,V₁}`, `{V₃,V₄}`,
`{V₆,V₇}` on the faces `x = 0`, `y = 0`, `z = 0`, and the opposite vertices
`V₅`, `V₈`, `V₂` on `x = 1`, `y = 1`, `z = 1`. This is the partition of
Lemma `lem:nonagon-face-pattern` (line 431).
-/

noncomputable section

open Real

namespace NgonsOnCube

lemma cos_pi_div_nine_pos : 0 < cos (π / 9) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- If `2R²(1 + cos(π/9))² = 3` then the side is `√6 tan(π/18)` (lines 1816–1828). -/
lemma nonagon_side_of {P : RegPoly 9} (h : 2 * P.R ^ 2 * (1 + cos (π / 9)) ^ 2 = 3) :
    P.side = sNon := by
  have hc := cos_pi_div_nine_pos
  have hpos : 0 < √6 / (2 * (1 + cos (π / 9))) := by positivity
  have hR : P.R = √6 / (2 * (1 + cos (π / 9))) := by
    have : P.R ^ 2 = (√6 / (2 * (1 + cos (π / 9)))) ^ 2 := by
      rw [div_pow, mul_pow, sqrt6_sq]
      field_simp
      linarith [h]
    exact (pow_left_inj₀ P.R_pos.le hpos.le two_ne_zero).1 this
  unfold RegPoly.side sNon
  rw [hR, show ((9 : ℕ) : ℝ) = 9 by norm_num]
  have hβ : π / 9 = 2 * (π / 18) := by ring
  have hcb : cos (π / 18) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  rw [hβ, sin_two_mul, cos_two_mul, tan_eq_sin_div_cos,
    show 1 + (2 * cos (π / 18) ^ 2 - 1) = 2 * cos (π / 18) ^ 2 by ring]
  field_simp

/-- **Uniqueness** of the nonagon side. -/
theorem nonagon_unique {s : ℝ} (hs : s ∈ SideLengths 9) : s = sNon := by
  obtain ⟨P, hP, rfl⟩ := hs
  have hodd : Odd 9 := ⟨4, rfl⟩
  have h := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at h
  have t0 := odd_pair_card_le_three hP hodd 0
  have t1 := odd_pair_card_le_three hP hodd 1
  have t2 := odd_pair_card_le_three hP hodd 2
  have m0 := amp_of_odd_three hP hodd 0 (by omega)
  have m1 := amp_of_odd_three hP hodd 1 (by omega)
  have m2 := amp_of_odd_three hP hodd 2 (by omega)
  simp only [Nat.cast_ofNat] at m0 m1 m2
  have sq : ∀ i : Fin 3, √(P.a i ^ 2 + P.b i ^ 2) * (1 + cos (π / 9)) = 1 →
      (P.a i ^ 2 + P.b i ^ 2) * (1 + cos (π / 9)) ^ 2 = 1 := by
    intro i hi
    have := congrArg (· ^ 2) hi
    simp only [mul_pow, one_pow] at this
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at this
  have s0 := sq 0 m0
  have s1 := sq 1 m1
  have s2 := sq 2 m2
  apply nonagon_side_of
  linear_combination (-(1 + cos (π / 9)) ^ 2) * P.sum_sq_coeffs + s0 + s1 + s2

/-! ### The explicit nonagon -/

/-- Amplitude `1/(1 + cos(π/9))`. -/
def nonM : ℝ := 1 / (1 + cos (π / 9))

lemma nonM_pos : 0 < nonM := by
  have := cos_pi_div_nine_pos; unfold nonM; positivity

lemma nonM_mul : nonM * (1 + cos (π / 9)) = 1 := by
  have := cos_pi_div_nine_pos; unfold nonM; field_simp

/-- The nonagon of Figure `fig:unique-nonagon`, centred at `(c₀, c₀, c₀)`,
`c₀ = cos(π/9)/(1 + cos(π/9))`. -/
def nonagonPoly : RegPoly 9 := triPoly 9 nonM (nonM * cos (π / 9)) (1 / 2) nonM_pos

lemma nonagonPoly_vertex (j : ℤ) (i : Fin 3) :
    nonagonPoly.vertex j i
      = nonM * cos (π / 9) - nonM * cos (2 * π * ((j : ℝ) - (1 / 2 + 3 * (i : ℕ))) / 9) := by
  rw [nonagonPoly, triPoly_vertex (by norm_num)]
  norm_num

lemma nonagonPoly_val0 {j : ℤ} {i : Fin 3}
    (h : (j : ℝ) - (1 / 2 + 3 * (i : ℕ)) = 1 / 2 ∨ (j : ℝ) - (1 / 2 + 3 * (i : ℕ)) = -(1 / 2)) :
    nonagonPoly.vertex j i = 0 := by
  rw [nonagonPoly_vertex]
  rcases h with h | h <;> rw [h]
  · rw [show 2 * π * (1 / 2) / 9 = π / 9 by ring]; ring
  · rw [show 2 * π * -(1 / 2) / 9 = -(π / 9) by ring, cos_neg]; ring

lemma nonagonPoly_val1 {j : ℤ} {i : Fin 3}
    (h : (j : ℝ) - (1 / 2 + 3 * (i : ℕ)) = 9 / 2 ∨ (j : ℝ) - (1 / 2 + 3 * (i : ℕ)) = -(9 / 2)) :
    nonagonPoly.vertex j i = 1 := by
  rw [nonagonPoly_vertex]
  have := nonM_mul
  rcases h with h | h <;> rw [h]
  · rw [show 2 * π * (9 / 2) / 9 = π by ring, cos_pi]; linarith
  · rw [show 2 * π * -(9 / 2) / 9 = -π by ring, cos_neg, cos_pi]; linarith

lemma nonagonPoly_inCube (j : ℤ) : InCube (nonagonPoly.vertex j) := by
  intro i
  rw [nonagonPoly_vertex]
  have hM := nonM_pos
  have hmul := nonM_mul
  constructor
  · have := cos_le_of_half (n := 9) (by norm_num) (t := (j : ℝ) - (1 / 2 + 3 * (i : ℕ)))
      (k := j - 3 * (i : ℕ) - 1) (by push_cast; ring)
    simp only [Nat.cast_ofNat] at this
    nlinarith
  · have := neg_one_le_cos (2 * π * ((j : ℝ) - (1 / 2 + 3 * (i : ℕ))) / 9)
    nlinarith

theorem nonagonPoly_inscribed : Inscribed nonagonPoly := by
  apply inscribed_of (by norm_num) nonagonPoly (fun j _ _ => nonagonPoly_inCube j)
  · intro j hj0 hj9
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨0, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨2, Or.inr (nonagonPoly_val1 (by norm_num))⟩
    · exact ⟨1, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨1, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨0, Or.inr (nonagonPoly_val1 (by norm_num))⟩
    · exact ⟨2, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨2, Or.inl (nonagonPoly_val0 (by norm_num))⟩
    · exact ⟨1, Or.inr (nonagonPoly_val1 (by norm_num))⟩
  · intro i
    fin_cases i
    · exact ⟨0, 5, by rw [nonagonPoly_val0 (by norm_num), nonagonPoly_val1 (by norm_num)]; norm_num⟩
    · exact ⟨3, 8, by rw [nonagonPoly_val0 (by norm_num), nonagonPoly_val1 (by norm_num)]; norm_num⟩
    · exact ⟨6, 2, by rw [nonagonPoly_val0 (by norm_num), nonagonPoly_val1 (by norm_num)]; norm_num⟩

theorem nonagonPoly_side : nonagonPoly.side = sNon := by
  apply nonagon_side_of
  rw [nonagonPoly, triPoly_R_sq]
  have := nonM_mul
  linear_combination (3 * (nonM * (1 + cos (π / 9))) + 3) * this

/-- **Theorem `thm:nonagonsizes`** (line 1714). -/
theorem nonagon : Claim.nonagon := by
  ext s
  simp only [Set.mem_singleton_iff]
  constructor
  · exact nonagon_unique
  · rintro rfl
    exact ⟨nonagonPoly, nonagonPoly_inscribed, nonagonPoly_side⟩

/-- **Table 1, `n = 9`.** -/
theorem table9 : Claim.table9 := nonagon

end NgonsOnCube
