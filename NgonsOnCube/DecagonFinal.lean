import NgonsOnCube.DecagonClass
import NgonsOnCube.Statements

noncomputable section
open Real
namespace NgonsOnCube

lemma dec_edges_full (P : RegPoly 10) (i : Fin 3) (k : ℤ)
    (h0 : P.vertex k i = 1) (h1 : P.vertex (k+1) i = 1)
    (h5 : P.vertex (k+5) i = 0) (h6 : P.vertex (k+5+1) i = 0) : DecFull P i := by
  have a := two_le_face_card_of_adjacent (by norm_num : 2 ≤ 10) P i 1 k h0 h1
  have b := two_le_face_card_of_adjacent (by norm_num : 2 ≤ 10) P i 0 (k+5) h5 h6
  unfold DecFull; omega

lemma dec_reduced_edges {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3) (hi : DecFull P i) :
    ∃ k : ℤ, 0 ≤ k ∧ k < 10 ∧ P.vertex k i = 1 ∧ P.vertex (k+1) i = 1 ∧
      P.vertex (k+5) i = 0 ∧ P.vertex (k+5+1) i = 0 := by
  obtain ⟨k,h0,h1,h5,h6⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP i hi
  have he (j : ℤ) : P.vertex (k%10+j) = P.vertex (k+j) := by
    rw [P.vertex_emod (by norm_num) (k%10+j), P.vertex_emod (by norm_num) (k+j)]
    congr 1; omega
  refine ⟨k%10, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_, ?_, ?_, ?_⟩
  · have hh := congrArg (fun p : Pt => p i) (he 0)
    simpa using hh.trans (by simpa using h0)
  · rw [he]; exact h1
  · rw [he]; exact h5
  · rw [show k%10+5+1 = k%10+6 by ring, he]; convert h6 using 2 <;> ring

lemma dec_shift_full {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3)
    (hi : DecFull P i) (k : ℤ) : DecFull (P.shift k) i := by
  obtain ⟨l,h0,h1,h5,h6⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP i hi
  apply dec_edges_full (P.shift k) i (l-k)
  · simpa only [RegPoly.shift_vertex, sub_add_cancel] using h0
  · rw [RegPoly.shift_vertex, show l-k+1+k = l+1 by ring]; exact h1
  · rw [RegPoly.shift_vertex, show l-k+5+k = l+5 by ring]; exact h5
  · rw [RegPoly.shift_vertex, show l-k+5+1+k = l+5+1 by ring]; exact h6

lemma dec_small_third {P : RegPoly 10} (hP : Inscribed P) (x y z : Fin 3)
    (hdot : ∀ a b : Pt, dot a b = a x*b x + a y*b y + a z*b z)
    (k j : ℤ) (hx : P.a x = decA 0 ∧ P.b x = decD 0)
    (hy : P.a y = decA k ∧ P.b y = decD k)
    (hcos : cos (RegPoly.angle 10 (0-k)) ^ 2 = (3-√5)/8)
    (hj : Lv (P.vertex j z)) (hj5 : Lv (P.vertex (j+5) z)) : False := by
  have hn := dec_opposite_contacts_norm hP z j hj hj5
  have he := frame_third_norm (a := P.a x) (b := P.b x) (c := P.a y) (d := P.b y)
    (e := P.a z) (f := P.b z) (t := decT)
    (by have a := P.a_sq; have b := P.b_sq; rw [hdot] at a b; nlinarith only [a,b])
    (by have h := P.ab; rwa [hdot] at h)
    (by rw [hx.1,hx.2]; exact dec_norm 0) (by rw [hy.1,hy.2]; exact dec_norm k)
  rw [hx.1,hx.2,hy.1,hy.2,dec_inner,mul_pow,hcos] at he
  have ht : 4 * decT ^ 2 * ((3-√5)/8) = (7-3*√5)/10 := by
    unfold decT
    linear_combination ((13-√5)/200) * sqrt5_sq
  rw [← mul_assoc, ht] at he
  nlinarith only [he, hn, sqrt5_bounds.1]

lemma dec_reduced_impossible {P : RegPoly 10} (hP : Inscribed P) (x y z : Fin 3)
    (hall : ∀ i : Fin 3, i = x ∨ i = y ∨ i = z)
    (hdot : ∀ a b : Pt, dot a b = a x*b x + a y*b y + a z*b z)
    (k : ℤ) (hk0 : 0 ≤ k) (hk10 : k < 10)
    (x0 : P.vertex 0 x = 1) (x1 : P.vertex 1 x = 1)
    (x5 : P.vertex 5 x = 0) (x6 : P.vertex 6 x = 0)
    (y0 : P.vertex k y = 1) (y1 : P.vertex (k+1) y = 1)
    (y5 : P.vertex (k+5) y = 0) (y6 : P.vertex (k+5+1) y = 0) : False := by
  have fullx := dec_edges_full P x 0 x0 x1 x5 x6
  have fully := dec_edges_full P y k y0 y1 y5 y6
  have nz : ¬ DecFull P z := by
    intro hz
    have hfull (i : Fin 3) : DecFull P i := by
      rcases hall i with rfl | rfl | rfl <;> assumption
    exact dec_no_three_full hP (hfull 0) (hfull 1) (hfull 2)
  have missing (j : ℤ)
      (hxj : ¬ (j%10 = 0 ∨ j%10 = 1 ∨ j%10 = 5 ∨ j%10 = 6))
      (hyj : ¬ (j%10 = k%10 ∨ j%10 = (k+1)%10 ∨ j%10 = (k+5)%10 ∨ j%10 = (k+6)%10)) :
      Lv (P.vertex j z) := by
    obtain ⟨f,hf⟩ := hP.1 j
    have hv : Lv (P.vertex j f.axis) := by
      have he := hf.2
      cases hft : f.top <;> simp [Face.level,hft] at he
      · exact Or.inl he
      · exact Or.inr he
    rcases hall f.axis with h | h | h
    · rw [h] at hv
      exact False.elim (hxj (dec_contact_only hP x 0 x0 x1 x5 x6 j hv))
    · rw [h] at hv
      exact False.elim (hyj (dec_contact_only hP y k y0 y1 y5 y6 j hv))
    · rwa [h] at hv
  have hsmall (j : ℤ) (hj : Lv (P.vertex j z)) (hj5 : Lv (P.vertex (j+5) z))
      (hc : cos (RegPoly.angle 10 (0-k)) ^ 2 = (3-√5)/8) : False := by
    exact dec_small_third hP x y z hdot k j
      (dec_edge_coeffs P x 0 x0 x1 x5).2 (dec_edge_coeffs P y k y0 y1 y5).2 hc hj hj5
  interval_cases k
  · exact nz (dec_three_contacts z 2 3 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 2 (by norm_num) (by norm_num)) (missing 3 (by norm_num) (by norm_num)) (missing 4 (by norm_num) (by norm_num)))
  · exact nz (dec_three_contacts z 3 4 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 3 (by norm_num) (by norm_num)) (missing 4 (by norm_num) (by norm_num)) (missing 8 (by norm_num) (by norm_num)))
  · apply hsmall 4 (missing 4 (by norm_num) (by norm_num)) (missing 9 (by norm_num) (by norm_num))
    rw [dec_cos_sq]; norm_num; rw [cs5_3.1]; ring
  · apply hsmall 2 (missing 2 (by norm_num) (by norm_num)) (missing 7 (by norm_num) (by norm_num))
    rw [dec_cos_sq]; norm_num; rw [cs5_2.1]; ring
  · exact nz (dec_three_contacts z 2 3 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 2 (by norm_num) (by norm_num)) (missing 3 (by norm_num) (by norm_num)) (missing 7 (by norm_num) (by norm_num)))
  · exact nz (dec_three_contacts z 2 3 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 2 (by norm_num) (by norm_num)) (missing 3 (by norm_num) (by norm_num)) (missing 4 (by norm_num) (by norm_num)))
  · exact nz (dec_three_contacts z 3 4 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 3 (by norm_num) (by norm_num)) (missing 4 (by norm_num) (by norm_num)) (missing 8 (by norm_num) (by norm_num)))
  · apply hsmall 4 (missing 4 (by norm_num) (by norm_num)) (missing 9 (by norm_num) (by norm_num))
    rw [dec_cos_sq]; norm_num; rw [cs5_3.1]; ring
  · apply hsmall 2 (missing 2 (by norm_num) (by norm_num)) (missing 7 (by norm_num) (by norm_num))
    rw [dec_cos_sq]; norm_num; rw [cs5_2.1]; ring
  · exact nz (dec_three_contacts z 2 3 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (missing 2 (by norm_num) (by norm_num)) (missing 3 (by norm_num) (by norm_num)) (missing 7 (by norm_num) (by norm_num)))

lemma dec_two_full_impossible {P : RegPoly 10} (hP : Inscribed P) (x y z : Fin 3)
    (hall : ∀ i : Fin 3, i = x ∨ i = y ∨ i = z)
    (hdot : ∀ a b : Pt, dot a b = a x*b x + a y*b y + a z*b z)
    (hx : DecFull P x) (hy : DecFull P y) : False := by
  obtain ⟨l,h0,h1,h5,h6⟩ := even_axis_opposite_edges (by norm_num : 10 = 2 * 5) (by norm_num) hP x hx
  let Q := P.shift l
  have hQ : Inscribed Q := RegPoly.shift_inscribed hP l
  obtain ⟨k,hk0,hk10,y0,y1,y5,y6⟩ := dec_reduced_edges hQ y (dec_shift_full hP y hy l)
  apply dec_reduced_impossible hQ x y z hall hdot k hk0 hk10 _ _ _ _ y0 y1 y5 y6
  · simpa [Q,RegPoly.shift_vertex] using h0
  · simpa [Q,RegPoly.shift_vertex,add_comm] using h1
  · simpa [Q,RegPoly.shift_vertex,add_comm] using h5
  · dsimp [Q]; rw [RegPoly.shift_vertex]
    convert h6 using 2 <;> ring

/-- A regular decagon cannot have all its vertices on the cube surface. -/
theorem no_inscribed_decagon (P : RegPoly 10) : ¬ Inscribed P := by
  intro hP
  have hsum := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at hsum
  have h0 := even_pair_card (by norm_num : 10 = 2 * 5) (by norm_num) hP 0
  have h1 := even_pair_card (by norm_num : 10 = 2 * 5) (by norm_num) hP 1
  have h2 := even_pair_card (by norm_num : 10 = 2 * 5) (by norm_num) hP 2
  have hpair : (DecFull P 0 ∧ DecFull P 1) ∨ (DecFull P 0 ∧ DecFull P 2) ∨
      (DecFull P 1 ∧ DecFull P 2) := by unfold DecFull; omega
  rcases hpair with h | h | h
  · exact dec_two_full_impossible hP 0 1 2 (by decide) (fun a b => rfl) h.1 h.2
  · exact dec_two_full_impossible hP 0 2 1 (by decide) (by intros; unfold dot; ring) h.1 h.2
  · exact dec_two_full_impossible hP 1 2 0 (by decide) (by intros; unfold dot; ring) h.1 h.2

theorem table10 : Claim.table10 := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro s ⟨P,hP,_⟩
  exact no_inscribed_decagon P hP

end NgonsOnCube
