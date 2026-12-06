import NgonsOnCube.Decagon

noncomputable section
open Real
namespace NgonsOnCube

lemma dec_cos_sq (k : ℤ) : cos (RegPoly.angle 10 k) ^ 2 =
    (1 + cos (RegPoly.angle 5 (k % 5))) / 2 := by
  rw [cos_sq]
  have he : 2 * RegPoly.angle 10 k = RegPoly.angle 5 k := by unfold RegPoly.angle; ring
  rw [he]
  have hp : cos (RegPoly.angle 5 k) = cos (RegPoly.angle 5 (k % 5)) := by
    conv_lhs => rw [← Int.emod_add_ediv_mul k 5]
    have he := RegPoly.angle_add_mul_n (n := 5) (by decide) (k%5) (k/5)
    norm_num only [Nat.cast_ofNat] at he
    rw [he, cos_add_int_mul_two_pi]
  rw [hp]; ring

lemma dec_cos_sq_ne_quarter (k : ℤ) : cos (RegPoly.angle 10 k) ^ 2 ≠ 1 / 4 := by
  rw [dec_cos_sq]
  have hl := Int.emod_nonneg k (by norm_num : (5 : ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 5)
  interval_cases h : k % 5 <;>
    simp only [cs5_0.1, cs5_1.1, cs5_2.1, cs5_3.1, cs5_4.1] <;>
    nlinarith [sqrt5_bounds.1, sqrt5_bounds.2]

def DecFull (P : RegPoly 10) (i : Fin 3) : Prop :=
  3 ≤ (faceSet P i 0).card + (faceSet P i 1).card

lemma dec_full_norm {P : RegPoly 10} (hP : Inscribed P) {i : Fin 3} (hi : DecFull P i) :
    P.a i ^ 2 + P.b i ^ 2 = decT := by
  obtain ⟨k, h0, h1, h5, _⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP i hi
  obtain ⟨_, ha, hb⟩ := dec_edge_coeffs P i k h0 h1 h5
  rw [ha, hb]; exact dec_norm k

lemma dec_no_three_full {P : RegPoly 10} (hP : Inscribed P)
    (h0 : DecFull P 0) (h1 : DecFull P 1) (h2 : DecFull P 2) : False := by
  obtain ⟨k, hk0, hk1, hk5, _⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP 0 h0
  obtain ⟨l, hl0, hl1, hl5, _⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP 1 h1
  obtain ⟨_, ha, hb⟩ := dec_edge_coeffs P 0 k hk0 hk1 hk5
  obtain ⟨_, hc, hd⟩ := dec_edge_coeffs P 1 l hl0 hl1 hl5
  have ht := dec_full_norm hP h2
  have he := frame_third_norm (a := P.a 0) (b := P.b 0) (c := P.a 1) (d := P.b 1)
    (e := P.a 2) (f := P.b 2) (t := decT)
    (by have a := P.a_sq; have b := P.b_sq; simp only [dot] at a b; nlinarith only [a,b])
    (by simpa only [dot] using P.ab) (dec_full_norm hP h0) (dec_full_norm hP h1)
  rw [ht, ha, hb, hc, hd, dec_inner] at he
  have hz : decT ^ 2 * (4 * cos (RegPoly.angle 10 (k-l)) ^ 2 - 1) = 0 := by nlinarith only [he]
  have hz' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ decT_pos.ne')
  exact dec_cos_sq_ne_quarter (k-l) (by linarith)

/-- On one face, the two edge endpoints exhaust all possible contacts. -/
lemma dec_face_only {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3) (v : ℝ)
    (hv : v = 0 ∨ v = 1) (k j : ℤ) (h0 : P.vertex k i = v)
    (h1 : P.vertex (k+1) i = v) (hj : P.vertex j i = v) :
    j % 10 = k % 10 ∨ j % 10 = (k+1) % 10 := by
  classical
  have mem (r : ℤ) (hr : P.vertex r i = v) : r % 10 ∈ faceSet P i v := by
    rw [mem_faceSet]
    exact ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
      by simpa using (congrArg (fun p : Pt => p i) (P.vertex_emod (by norm_num) r)).symm.trans hr⟩
  have hsub : {k % 10, (k+1)%10} ⊆ faceSet P i v := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem _ h0
    · exact mem _ h1
  have hne : k % 10 ≠ (k+1)%10 := by omega
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by simpa [hne] using card_face_le_two (by norm_num : 0 < 10) hP i hv)
  have hm := mem j hj
  rw [← heq] at hm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

lemma dec_contact_only {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3) (k : ℤ)
    (h0 : P.vertex k i = 1) (h1 : P.vertex (k+1) i = 1)
    (h5 : P.vertex (k+5) i = 0) (h6 : P.vertex (k+5+1) i = 0)
    (j : ℤ) (hj : Lv (P.vertex j i)) :
    j%10 = k%10 ∨ j%10 = (k+1)%10 ∨ j%10 = (k+5)%10 ∨ j%10 = (k+6)%10 := by
  rcases hj with hj | hj
  · have h := dec_face_only hP i 0 (Or.inl rfl) (k+5) j h5 h6 hj
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by convert h using 2 <;> ring)))
  · have h := dec_face_only hP i 1 (Or.inr rfl) k j h0 h1 hj
    exact h.elim Or.inl (fun h => Or.inr (Or.inl h))

lemma dec_three_contacts {P : RegPoly 10} (i : Fin 3) (j k l : ℤ)
    (hj : 0 ≤ j ∧ j < 10) (hk : 0 ≤ k ∧ k < 10) (hl : 0 ≤ l ∧ l < 10)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (vj : Lv (P.vertex j i)) (vk : Lv (P.vertex k i)) (vl : Lv (P.vertex l i)) :
    DecFull P i := by
  classical
  have mem (r : ℤ) (hr : 0 ≤ r ∧ r < 10) (hv : Lv (P.vertex r i)) :
      r ∈ faceSet P i 0 ∪ faceSet P i 1 := by
    simp only [Finset.mem_union, mem_faceSet]
    exact hv.elim (fun h => Or.inl ⟨hr,h⟩) (fun h => Or.inr ⟨hr,h⟩)
  have hsub : {j,k,l} ⊆ faceSet P i 0 ∪ faceSet P i 1 := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact mem _ hj vj
    · exact mem _ hk vk
    · exact mem _ hl vl
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa [DecFull, hjk, hjl, hkl] using hcard

end NgonsOnCube
