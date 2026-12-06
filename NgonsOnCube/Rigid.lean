import NgonsOnCube.Contact

/-!
# Rigid contact patterns and a three-fold template

Tools shared by the nonagon (Theorem `thm:nonagonsizes`) and the dodecagon (line 372).

* `amp_of_odd_three`: for odd `n`, if a pair of opposite faces holds three vertices
  (an edge on one face, the opposite vertex on the other: Lemma `lem:odd`, part 2),
  that coordinate's amplitude satisfies `M (1 + cos (π/n)) = 1`. This is the paper's
  "`(1 + cos α) Mᵢ = 1`" (line 1813).
* `amp_of_two_two`: if both faces of an axis hold two vertices (opposite edges), then
  `2 M cos (π/n) = 1`.
* `triPoly`: the regular `n`-gon whose three coordinates are
  `c₀ - M cos (2π (j - z₀ - i·n/3)/n)`, i.e. three congruent sinusoids `120°` apart.
  These coefficient vectors are orthogonal of equal length, with `R² = 3M²/2`.
-/

noncomputable section

open Real

namespace NgonsOnCube

variable {n : ℕ}

/-! ### Values of a sampled sinusoid next to its peak -/

lemma int_eq_zero_or_one_of_near_half {m : ℤ} (h : |(m : ℝ) - 1 / 2| ≤ 1 / 2) :
    m = 0 ∨ m = 1 := by
  rw [abs_le] at h
  have h1 : (0 : ℝ) ≤ m := by linarith
  have h2 : (m : ℝ) ≤ 1 := by linarith
  have : 0 ≤ m := by exact_mod_cast h1
  have : m ≤ 1 := by exact_mod_cast h2
  omega

lemma int_eq_zero_of_near_zero {m : ℤ} (h : |(m : ℝ)| ≤ 1 / 2) : m = 0 := by
  rw [abs_le] at h
  have h1 : (-1 : ℝ) < m := by linarith
  have h2 : (m : ℝ) < 1 := by linarith
  have : -1 < m := by exact_mod_cast h1
  have : m < 1 := by exact_mod_cast h2
  omega

/-- Within half a step of a half-integer peak, the sample is `cos (π/n)`. -/
lemma cos_of_near_half (hn : 0 < n) {j q k : ℤ} {w : ℝ} (hw : w = k + 1 / 2)
    (hq : |(j : ℝ) - w - q * n| ≤ 1 / 2) : cos (2 * π * (j - w) / n) = cos (π / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : (j : ℝ) - w - q * n = ((j - q * n - k : ℤ) : ℝ) - 1 / 2 := by
    rw [hw]; push_cast; ring
  rw [← cos_period ((j : ℝ) - w) q hn', hm]
  rw [hm] at hq
  rcases int_eq_zero_or_one_of_near_half hq with h | h <;> rw [h] <;> push_cast
  · rw [show 2 * π * (0 - 1 / 2) / n = -(π / n) by ring, cos_neg]
  · rw [show 2 * π * (1 - 1 / 2) / n = π / n by ring]

/-- Within half a step of an integer peak, the sample is the peak value `1`. -/
lemma cos_of_near_int (hn : 0 < n) {j q k : ℤ} {w : ℝ} (hw : w = k)
    (hq : |(j : ℝ) - w - q * n| ≤ 1 / 2) : cos (2 * π * (j - w) / n) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : (j : ℝ) - w - q * n = ((j - q * n - k : ℤ) : ℝ) := by rw [hw]; push_cast; ring
  rw [← cos_period ((j : ℝ) - w) q hn', hm]
  rw [hm] at hq
  rw [int_eq_zero_of_near_zero hq]; simp

lemma cos_shift_half (hn : 0 < n) (j z : ℝ) :
    cos (2 * π * (j - z) / n) = -cos (2 * π * (j - (z + n / 2)) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : 2 * π * (j - (z + n / 2)) / n = 2 * π * (j - z) / n - π := by field_simp; ring
  rw [this, cos_sub_pi, neg_neg]

lemma coeffs_pos_of_card {P : RegPoly n} (hP : Inscribed P) {i : Fin 3} {v : ℝ}
    (hv : v = 0 ∨ v = 1) (h : 0 < (faceSet P i v).card) : 0 < P.a i ^ 2 + P.b i ^ 2 := by
  rcases (add_nonneg (sq_nonneg (P.a i)) (sq_nonneg (P.b i))).eq_or_lt with h0 | h0
  · rw [faceSet_eq_empty_of_coeffs_zero hP h0.symm hv] at h; simp at h
  · exact h0

/-! ### Rigid patterns -/

/-- **Two pairs**: both faces of axis `i` hold two vertices, so `2 Mᵢ cos(π/n) = 1`. -/
theorem amp_of_two_two {P : RegPoly n} (hn : 0 < n) (hP : Inscribed P) (i : Fin 3)
    (h0 : 2 ≤ (faceSet P i 0).card) (h1 : 2 ≤ (faceSet P i 1).card) :
    2 * √(P.a i ^ 2 + P.b i ^ 2) * cos (π / n) = 1 := by
  have hM := coeffs_pos_of_card hP (Or.inr rfl) (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  obtain ⟨k0, hk0⟩ := half_of_two_le_card _ (h0.trans c0)
  obtain ⟨k1, hk1⟩ := half_of_two_le_card _ (h1.trans c1)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 0).card)
  obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨q0, hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  obtain ⟨q1, hq1⟩ := near_of_mem_top hn hP hM hz hj1
  have v0 := (mem_faceSet.1 hj0).2
  have v1 := (mem_faceSet.1 hj1).2
  rw [hz, cos_shift_half hn, cos_of_near_half hn hk0 hq0] at v0
  rw [hz, cos_of_near_half hn hk1 hq1] at v1
  linarith

/-- **Edge plus opposite vertex** (odd `n`): if axis `i` holds three vertices, then
`Mᵢ (1 + cos(π/n)) = 1`. -/
theorem amp_of_odd_three {P : RegPoly n} (hP : Inscribed P) (hodd : Odd n) (i : Fin 3)
    (h3 : (faceSet P i 0).card + (faceSet P i 1).card = 3) :
    √(P.a i ^ 2 + P.b i ^ 2) * (1 + cos (π / n)) = 1 := by
  have hn : 0 < n := hodd.pos
  have le0 := card_face_le_two hn hP i (Or.inl rfl)
  have le1 := card_face_le_two hn hP i (Or.inr rfl)
  have hM := coeffs_pos_of_card hP (Or.inr rfl) (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  obtain ⟨m, hm⟩ := hodd
  have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 0).card)
  obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨q0, hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  obtain ⟨q1, hq1⟩ := near_of_mem_top hn hP hM hz hj1
  have v0 := (mem_faceSet.1 hj0).2
  have v1 := (mem_faceSet.1 hj1).2
  rw [hz, cos_shift_half hn] at v0
  rw [hz] at v1
  rcases (by omega : 2 ≤ (faceSet P i 0).card ∨ 2 ≤ (faceSet P i 1).card) with h | h
  · -- edge on the bottom face, single vertex on the top face
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.trans c0)
    rw [cos_of_near_half hn hk hq0] at v0
    rw [cos_of_near_int hn (k := k - m) (by push_cast; linarith) hq1] at v1
    linarith
  · -- edge on the top face, single vertex on the bottom face
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.trans c1)
    rw [cos_of_near_half hn hk hq1] at v1
    rw [cos_of_near_int hn (k := k + m + 1) (by push_cast; linarith) hq0] at v0
    linarith

/-! ### Three directions `120°` apart -/

lemma cos_add_cos_add_cos (ψ : ℝ) : cos ψ + cos (ψ + 2 * π / 3) + cos (ψ + 4 * π / 3) = 0 := by
  have h1 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
  have h2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h3 : cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; ring
  have h4 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  rw [cos_add, cos_add, h1, h2, h3, h4]; ring

lemma sin_add_sin_add_sin (ψ : ℝ) : sin ψ + sin (ψ + 2 * π / 3) + sin (ψ + 4 * π / 3) = 0 := by
  have h1 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
  have h2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h3 : cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; ring
  have h4 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  rw [sin_add, sin_add, h1, h2, h3, h4]; ring

lemma three_dir_sums (φ : ℝ) :
    cos φ ^ 2 + cos (φ + 2 * π / 3) ^ 2 + cos (φ + 4 * π / 3) ^ 2 = 3 / 2 ∧
    sin φ ^ 2 + sin (φ + 2 * π / 3) ^ 2 + sin (φ + 4 * π / 3) ^ 2 = 3 / 2 ∧
    cos φ * sin φ + cos (φ + 2 * π / 3) * sin (φ + 2 * π / 3)
      + cos (φ + 4 * π / 3) * sin (φ + 4 * π / 3) = 0 := by
  have hc := cos_add_cos_add_cos (2 * φ)
  have hs := sin_add_sin_add_sin (2 * φ)
  have e1 : 2 * (φ + 2 * π / 3) = 2 * φ + 4 * π / 3 := by ring
  have e2 : 2 * (φ + 4 * π / 3) = (2 * φ + 2 * π / 3) + 2 * π := by ring
  have hcs : cos φ ^ 2 + cos (φ + 2 * π / 3) ^ 2 + cos (φ + 4 * π / 3) ^ 2 = 3 / 2 := by
    rw [cos_sq φ, cos_sq (φ + 2 * π / 3), cos_sq (φ + 4 * π / 3), e1, e2, cos_add_two_pi]
    linarith
  refine ⟨hcs, ?_, ?_⟩
  · have := sin_sq_add_cos_sq φ
    have := sin_sq_add_cos_sq (φ + 2 * π / 3)
    have := sin_sq_add_cos_sq (φ + 4 * π / 3)
    linarith
  · have k : ∀ x : ℝ, cos x * sin x = sin (2 * x) / 2 := by intro x; rw [sin_two_mul]; ring
    rw [k, k, k, e1, e2, sin_add_two_pi]
    linarith

/-- The direction angle of axis `i` in the template. -/
def triAngle (n : ℕ) (z₀ : ℝ) (i : Fin 3) : ℝ := 2 * π * z₀ / n + 2 * π * (i : ℕ) / 3

lemma triAngle_zero (z₀ : ℝ) : triAngle n z₀ 0 = 2 * π * z₀ / n := by simp [triAngle]
lemma triAngle_one (z₀ : ℝ) : triAngle n z₀ 1 = 2 * π * z₀ / n + 2 * π / 3 := by
  simp [triAngle]
lemma triAngle_two (z₀ : ℝ) : triAngle n z₀ 2 = 2 * π * z₀ / n + 4 * π / 3 := by
  simp [triAngle]; ring

/-- Template: coordinate `i` of vertex `j` is `c₀ - M cos (2π (j - z₀ - i·n/3)/n)`. -/
def triPoly (n : ℕ) (M c₀ z₀ : ℝ) (hM : 0 < M) : RegPoly n where
  c := fun _ => c₀
  a := fun i => -M * cos (triAngle n z₀ i)
  b := fun i => -M * sin (triAngle n z₀ i)
  R := M * √(3 / 2)
  R_pos := by positivity
  a_sq := by
    obtain ⟨h, -, -⟩ := three_dir_sums (2 * π * z₀ / n)
    simp only [dot, triAngle_zero, triAngle_one, triAngle_two]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linear_combination M ^ 2 * h
  b_sq := by
    obtain ⟨-, h, -⟩ := three_dir_sums (2 * π * z₀ / n)
    simp only [dot, triAngle_zero, triAngle_one, triAngle_two]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linear_combination M ^ 2 * h
  ab := by
    obtain ⟨-, -, h⟩ := three_dir_sums (2 * π * z₀ / n)
    simp only [dot, triAngle_zero, triAngle_one, triAngle_two]
    linear_combination M ^ 2 * h

lemma triPoly_vertex (hn : n ≠ 0) {M c₀ z₀ : ℝ} (hM : 0 < M) (j : ℤ) (i : Fin 3) :
    (triPoly n M c₀ z₀ hM).vertex j i
      = c₀ - M * cos (2 * π * ((j : ℝ) - (z₀ + n / 3 * (i : ℕ))) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [RegPoly.vertex_apply]
  simp only [triPoly]
  have e : 2 * π * ((j : ℝ) - (z₀ + n / 3 * (i : ℕ))) / n
      = RegPoly.angle n j - triAngle n z₀ i := by
    unfold RegPoly.angle triAngle; field_simp
  rw [e, cos_sub]; ring

lemma triPoly_R_sq {M c₀ z₀ : ℝ} (hM : 0 < M) : (triPoly n M c₀ z₀ hM).R ^ 2 = 3 / 2 * M ^ 2 := by
  simp only [triPoly]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- `cos (2π t / n) ≤ cos (π / n)` when `t` is a half-integer. -/
lemma cos_le_of_half (hn : 0 < n) {t : ℝ} {k : ℤ} (ht : t = k + 1 / 2) :
    cos (2 * π * t / n) ≤ cos (π / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨q, hq⟩ := exists_int_near t hn'
  rw [← cos_period t q hn'.ne', ← cos_abs (2 * π * (t - q * n) / n)]
  have hs : 1 / 2 ≤ |t - q * n| := by
    have e : t - q * n = ((k - q * n : ℤ) : ℝ) + 1 / 2 := by rw [ht]; push_cast; ring
    rw [e]
    rcases le_or_gt 0 (k - q * n) with h | h
    · have : (0 : ℝ) ≤ ((k - q * n : ℤ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : ((k - q * n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k - q * n ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  have e2 : |2 * π * (t - q * n) / n| = 2 * π * |t - q * n| / n := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hn']
  rw [e2]
  apply cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hn']; nlinarith [pi_pos]
  · rw [div_le_div_iff_of_pos_right hn']; nlinarith [pi_pos]

end NgonsOnCube
