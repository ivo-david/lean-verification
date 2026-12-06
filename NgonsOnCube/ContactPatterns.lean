import NgonsOnCube.Rigid

/-! General contact patterns, including the even-polygon statement used for decagons. -/
noncomputable section
open Real
namespace NgonsOnCube

lemma two_le_face_card_of_adjacent {n : ℕ} (hn : 2 ≤ n) (P : RegPoly n)
    (i : Fin 3) (v : ℝ) (k : ℤ) (h0 : P.vertex k i = v) (h1 : P.vertex (k + 1) i = v) :
    2 ≤ (faceSet P i v).card := by
  have hn0 : n ≠ 0 := by omega
  have hnZ : (1 : ℤ) < n := by exact_mod_cast hn
  have mem0 : k % n ∈ faceSet P i v := by
    rw [mem_faceSet]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      by rw [← P.vertex_emod hn0]; exact h0⟩
  have mem1 : (k + 1) % n ∈ faceSet P i v := by
    rw [mem_faceSet]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      by rw [← P.vertex_emod hn0]; exact h1⟩
  have hne : (k + 1) % (n : ℤ) ≠ k % n := by
    intro he
    have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
    rw [show k + 1 - k = 1 by ring, Int.emod_eq_of_lt (by norm_num) hnZ] at hh
    omega
  have hsub : {k % (n : ℤ), (k + 1) % n} ⊆ faceSet P i v := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simpa [hne.symm] using hc

/-- If an axis of an even polygon has at least three contacts, it supports two
opposite edges. This is for every axis and every even n >= 4, not just n=8. -/
theorem even_axis_opposite_edges {n m : ℕ} (hnm : n = 2 * m) (hm : 2 ≤ m)
    {P : RegPoly n} (hP : Inscribed P) (i : Fin 3)
    (h3 : 3 ≤ (faceSet P i 0).card + (faceSet P i 1).card) :
    ∃ k : ℤ, P.vertex k i = 1 ∧ P.vertex (k + 1) i = 1 ∧
      P.vertex (k + m) i = 0 ∧ P.vertex (k + m + 1) i = 0 := by
  have hn : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (n : ℝ) = 2 * m := by exact_mod_cast hnm
  have L := card_face_le_two hn hP i (Or.inl rfl)
  have U := card_face_le_two hn hP i (Or.inr rfl)
  have hM : 0 < P.a i ^ 2 + P.b i ^ 2 := coeffs_pos_of_card hP (Or.inr rfl) (by omega)
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z = k + 1 / 2 := by
    rcases (by omega : 2 ≤ (faceSet P i 1).card ∨ 2 ≤ (faceSet P i 0).card) with h | h
    · exact half_of_two_le_card _ (h.trans c1)
    · obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.trans c0)
      exact ⟨k - m, by push_cast; linarith⟩
  obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 0).card)
  obtain ⟨q1, hq1⟩ := near_of_mem_top hn hP hM hz hj1
  obtain ⟨q0, hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  have v1 := (mem_faceSet.1 hj1).2
  have v0 := (mem_faceSet.1 hj0).2
  have hw : z + (n : ℝ) / 2 = ((k + m : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
  rw [hz, cos_of_near_half hn hk hq1] at v1
  rw [hz, cos_shift_half hn, cos_of_near_half hn hw hq0] at v0
  have o0 : cos (2 * π * (-(1 / 2) : ℝ) / n) = cos (π / n) := by
    rw [show 2 * π * (-(1 / 2) : ℝ) / n = -(π / n) by ring, cos_neg]
  have o1 : cos (2 * π * (1 / 2 : ℝ) / n) = cos (π / n) := by congr 1; ring
  have o2 : cos (2 * π * ((m : ℝ) - 1 / 2) / n) = -cos (π / n) := by
    rw [show 2 * π * ((m : ℝ) - 1 / 2) / n = π - π / n by
      field_simp; nlinarith [hnr]]
    exact cos_pi_sub _
  have o3 : cos (2 * π * ((m : ℝ) + 1 / 2) / n) = -cos (π / n) := by
    rw [show 2 * π * ((m : ℝ) + 1 / 2) / n = π / n + π by
      field_simp; nlinarith [hnr]]
    exact cos_add_pi _
  refine ⟨k, ?_, ?_, ?_, ?_⟩ <;> rw [hz, hk] <;> push_cast
  · rw [show (k : ℝ) - (k + 1 / 2) = -(1 / 2) by ring, o0]; linarith
  · rw [show (k : ℝ) + 1 - (k + 1 / 2) = 1 / 2 by ring, o1]; linarith
  · rw [show (k : ℝ) + m - (k + 1 / 2) = m - 1 / 2 by ring, o2]; linarith
  · rw [show (k : ℝ) + m + 1 - (k + 1 / 2) = m + 1 / 2 by ring, o3]; linarith

theorem even_pair_card {n m : ℕ} (hnm : n = 2 * m) (hm : 2 ≤ m)
    {P : RegPoly n} (hP : Inscribed P) (i : Fin 3) :
    (faceSet P i 0).card + (faceSet P i 1).card ≤ 2 ∨
      ((faceSet P i 0).card = 2 ∧ (faceSet P i 1).card = 2) := by
  by_cases h : (faceSet P i 0).card + (faceSet P i 1).card ≤ 2
  · exact Or.inl h
  obtain ⟨k, h0, h1, h2, h3⟩ := even_axis_opposite_edges hnm hm hP i (by omega)
  have hn : 2 ≤ n := by omega
  have a := two_le_face_card_of_adjacent hn P i 1 k h0 h1
  have b := two_le_face_card_of_adjacent hn P i 0 (k + m) h2 h3
  have c := card_face_le_two (by omega) hP i (Or.inl rfl)
  have d := card_face_le_two (by omega) hP i (Or.inr rfl)
  exact Or.inr ⟨by omega, by omega⟩

end NgonsOnCube
