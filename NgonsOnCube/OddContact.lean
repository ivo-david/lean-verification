import NgonsOnCube.HeptagonClass
import NgonsOnCube.ContactPatterns

noncomputable section
open Real
namespace NgonsOnCube

/-- For every odd size and every axis with three contacts, an edge lies on one
face and the opposite vertex lies on the other face, with explicit indices. -/
theorem odd_axis_edge_vertex {n m : ℕ} (hnm : n = 2*m+1) (hm : 1 ≤ m)
    {P : RegPoly n} (hP : Inscribed P) (i : Fin 3)
    (h3 : (faceSet P i 0).card + (faceSet P i 1).card = 3) :
    ∃ k : ℤ, ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ P.vertex k i = v ∧
      P.vertex (k+1) i = v ∧ P.vertex (k+m+1) i = 1-v := by
  have hn : 0 < n := by omega
  have hnr : (n : ℝ) = 2*m+1 := by exact_mod_cast hnm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have L := card_face_le_two hn hP i (Or.inl rfl)
  have U := card_face_le_two hn hP i (Or.inr rfl)
  have hM := coeffs_pos_of_card hP (Or.inr rfl) (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨z,hz⟩ := coord_sinusoid hn.ne' P i
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  obtain ⟨j1,hj1⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨j0,hj0⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 0).card)
  obtain ⟨q1,hq1⟩ := near_of_mem_top hn hP hM hz hj1
  obtain ⟨q0,hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  have v1 := (mem_faceSet.1 hj1).2
  have v0 := (mem_faceSet.1 hj0).2
  have o0 : cos (2*π*(-(1/2) : ℝ)/n) = cos (π/n) := by
    rw [show 2*π*(-(1/2) : ℝ)/n = -(π/n) by ring, cos_neg]
  have o1 : cos (2*π*(1/2 : ℝ)/n) = cos (π/n) := by congr 1; ring
  have o2 : cos (2*π*((m : ℝ)+1/2)/n) = -1 := by
    rw [show 2*π*((m : ℝ)+1/2)/n = π by field_simp; nlinarith [hnr], cos_pi]
  have o3 : cos (2*π*(m : ℝ)/n) = -cos (π/n) := by
    rw [show 2*π*(m : ℝ)/n = π-π/n by field_simp; nlinarith [hnr], cos_pi_sub]
  have o4 : cos (2*π*((m : ℝ)+1)/n) = -cos (π/n) := by
    rw [show 2*π*((m : ℝ)+1)/n = π/n+π by field_simp; nlinarith [hnr], cos_add_pi]
  have o5 : cos (2*π*(2*(m : ℝ)+1)/n) = 1 := by
    rw [show 2*π*(2*(m : ℝ)+1)/n = 2*π by field_simp; nlinarith [hnr], cos_two_pi]
  rcases (by omega : 2 ≤ (faceSet P i 1).card ∨ 2 ≤ (faceSet P i 0).card) with h | h
  · obtain ⟨k,hk⟩ := half_of_two_le_card _ (h.trans c1)
    have hw : z + (n : ℝ)/2 = ((k+m+1 : ℤ) : ℝ) := by push_cast; linarith
    rw [hz,cos_of_near_half hn hk hq1] at v1
    rw [hz,cos_shift_half hn,cos_of_near_int hn hw hq0] at v0
    refine ⟨k,1,Or.inr rfl,?_,?_,?_⟩ <;> rw [hz,hk] <;> push_cast
    · rw [show (k : ℝ)-(k+1/2) = -(1/2) by ring,o0]; linarith
    · rw [show (k : ℝ)+1-(k+1/2) = 1/2 by ring,o1]; linarith
    · rw [show (k : ℝ)+m+1-(k+1/2) = m+1/2 by ring,o2]; linarith
  · obtain ⟨k,hk⟩ := half_of_two_le_card _ (h.trans c0)
    have hw : z = ((k-m : ℤ) : ℝ) := by push_cast; linarith
    rw [hz,cos_of_near_int hn hw hq1] at v1
    rw [hz,cos_shift_half hn,cos_of_near_half hn hk hq0] at v0
    refine ⟨k,0,Or.inl rfl,?_,?_,?_⟩ <;> rw [hz,hw] <;> push_cast
    · rw [show (k : ℝ)-(k-m) = m by ring,o3]; linarith
    · rw [show (k : ℝ)+1-(k-m) = m+1 by ring,o4]; linarith
    · rw [show (k : ℝ)+m+1-(k-m) = 2*m+1 by ring,o5]; linarith

/-! ### Exact contact assignments -/

private lemma assignment_card_le {n : ℕ} {P : RegPoly n}
    (f : ℤ → Face) (hf : ∀ j, OnFace (f j) (P.vertex j)) (i : Fin 3) :
    ((Finset.Ico 0 (n : ℤ)).filter (fun j => (f j).axis = i)).card ≤
      (faceSet P i 0).card + (faceSet P i 1).card := by
  classical
  refine (Finset.card_le_card (t := faceSet P i 0 ∪ faceSet P i 1) ?_).trans
    (Finset.card_union_le _ _)
  intro j hj
  obtain ⟨hj, hi⟩ := Finset.mem_filter.mp hj
  have hv := (hf j).2
  rw [hi] at hv
  rcases face_level_cases (f j) with hl | hl
  · exact Finset.mem_union_left _ (mem_faceSet.mpr ⟨Finset.mem_Ico.mp hj, hv.trans hl⟩)
  · exact Finset.mem_union_right _ (mem_faceSet.mpr ⟨Finset.mem_Ico.mp hj, hv.trans hl⟩)

private lemma on_axis_emod {n : ℕ} (hn : 0 < n) (P : RegPoly n)
    (j : ℤ) (i : Fin 3) {v : ℝ} (hv : P.vertex j i = v) : j % n ∈ faceSet P i v := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  exact mem_faceSet.mpr ⟨⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩,
    by rw [← P.vertex_emod hn.ne']; exact hv⟩

/-- With an edge and its opposite vertex on an axis, these are all its contacts. -/
lemma odd_axis_contacts_iff {n m : ℕ} (hnm : n = 2*m+1) (hm : 1 ≤ m)
    {P : RegPoly n} (hP : Inscribed P) (i : Fin 3) (k : ℤ) {v : ℝ}
    (hv : v = 0 ∨ v = 1) (h0 : P.vertex k i = v) (h1 : P.vertex (k+1) i = v)
    (h2 : P.vertex (k+m+1) i = 1-v) (j : ℤ) :
    (P.vertex j i = v ↔ j % n = k % n ∨ j % n = (k+1) % n) ∧
    (P.vertex j i = 1-v ↔ j % n = (k+m+1) % n) := by
  have hn : 0 < n := by omega
  have hnZ : (1 : ℤ) < n := by omega
  have hnodd : Odd n := ⟨m, by omega⟩
  have hv' : 1-v = 0 ∨ 1-v = 1 := by rcases hv with rfl | rfl <;> norm_num
  have hpair : (faceSet P i v).card + (faceSet P i (1-v)).card ≤ 3 := by
    have h := odd_pair_card_le_three hP hnodd i
    rcases hv with rfl | rfl <;> norm_num at * <;> omega
  have ha := on_axis_emod hn P k i h0
  have hb := on_axis_emod hn P (k+1) i h1
  have hc := on_axis_emod hn P (k+m+1) i h2
  have hne : (k+1) % (n : ℤ) ≠ k % n := by
    intro he
    have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
    rw [show k+1-k = 1 by ring, Int.emod_eq_of_lt (by norm_num) hnZ] at hh
    omega
  have hsub : {k % (n : ℤ), (k+1) % n} ⊆ faceSet P i v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have hcard' := Finset.card_pos.mpr ⟨_, hc⟩
  have htwo : ({k % (n : ℤ), (k+1) % n} : Finset ℤ).card = 2 := by simp [hne.symm]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsub' : {(k+m+1) % (n : ℤ)} ⊆ faceSet P i (1-v) := by simpa using hc
  have heq' := Finset.eq_of_subset_of_card_le hsub' (by simp; omega)
  constructor
  · constructor
    · intro e
      have := on_axis_emod hn P j i e
      rw [← heq] at this
      simpa using this
    · intro e
      rw [P.vertex_emod hn.ne' j]
      rcases e with e | e
      · rw [e, ← P.vertex_emod hn.ne']; exact h0
      · rw [e, ← P.vertex_emod hn.ne']; exact h1
  · constructor
    · intro e
      have := on_axis_emod hn P j i e
      rw [← heq'] at this
      simpa using this
    · intro e
      rw [P.vertex_emod hn.ne' j, e, ← P.vertex_emod hn.ne']; exact h2

private lemma nonagon_triples_finite : ∀ u v : Fin 9,
    (∀ j : Fin 9, (j.val : ℤ) = 0 ∨ j.val = 1 ∨ j.val = 5 ∨
      ((j.val : ℤ) - u.val) % 9 = 0 ∨ ((j.val : ℤ) - u.val) % 9 = 1 ∨
      ((j.val : ℤ) - u.val) % 9 = 5 ∨ ((j.val : ℤ) - v.val) % 9 = 0 ∨
      ((j.val : ℤ) - v.val) % 9 = 1 ∨ ((j.val : ℤ) - v.val) % 9 = 5) →
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) := by decide

/-- The three opposite-face pairs carry the exact contact triples, in cyclic order.
The first face in each pair carries the consecutive vertices; its opposite face
carries the singleton. The equivalences include vertices on cube edges. -/
theorem nonagon_face_pattern {P : RegPoly 9} (hP : Inscribed P) :
    ∃ k : ℤ, ∃ σ : Equiv.Perm (Fin 3), ∃ v : Fin 3 → ℝ,
      (∀ i, v i = 0 ∨ v i = 1) ∧ ∀ (i : Fin 3) (j : ℤ),
      let t := k + 3 * (i.val : ℤ)
      (P.vertex j (σ i) = v i ↔ (j-t) % 9 = 0 ∨ (j-t) % 9 = 1) ∧
      (P.vertex j (σ i) = 1-v i ↔ (j-t) % 9 = 5) := by
  classical
  have hsum := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at hsum
  have hodd : Odd 9 := ⟨4, by decide⟩
  have bounds := odd_pair_card_le_three hP hodd
  have full (i : Fin 3) : (faceSet P i 0).card + (faceSet P i 1).card = 3 := by
    have := bounds 0; have := bounds 1; have := bounds 2
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  choose k v hv h0 h1 h2 using fun i =>
    odd_axis_edge_vertex (m := 4) (by decide) (by decide) hP i (full i)
  have contact (i : Fin 3) (j : ℤ) :
      (P.vertex j i = v i ↔ (j-k i) % 9 = 0 ∨ (j-k i) % 9 = 1) ∧
      (P.vertex j i = 1-v i ↔ (j-k i) % 9 = 5) := by
    obtain ⟨a, b⟩ := odd_axis_contacts_iff (m := 4) (by decide) (by decide)
      hP i (k i) (hv i) (h0 i) (h1 i) (h2 i) j
    simp only [Nat.cast_ofNat] at a b
    constructor
    · rw [a]; omega
    · rw [b]; omega
  let idx (i : Fin 3) : Fin 9 := ⟨((k i-k 0) % 9).toNat, by omega⟩
  have idx_eq (i : Fin 3) : ((idx i).val : ℤ) = (k i-k 0) % 9 := by
    change (((k i-k 0) % 9).toNat : ℤ) = _
    omega
  have cover (j : Fin 9) := vertex_cover hP (k 0 + j.val)
  have mods := nonagon_triples_finite (idx 1) (idx 2) (by
    intro j
    obtain ⟨i, hi⟩ := cover j
    unfold Lv at hi
    have h : P.vertex (k 0 + j.val) i = v i ∨ P.vertex (k 0 + j.val) i = 1-v i := by
      rcases hv i with h | h <;> rw [h] <;> norm_num <;> tauto
    rw [(contact i _).1, (contact i _).2] at h
    have hj : (j.val : ℤ) < 9 := by exact_mod_cast j.isLt
    rw [idx_eq, idx_eq]
    rcases fin3_cases i with rfl | rfl | rfl <;> omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
      (k (σ i)-k 0) % 9 = 3 * (i.val : ℤ) := by
    rcases mods with ⟨u, v'⟩ | ⟨u, v'⟩
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      change (k i-k 0) % 9 = 3 * (i.val : ℤ)
      rcases fin3_cases i with rfl | rfl | rfl
      · simp
      · rw [← idx_eq, u]; decide
      · rw [← idx_eq, v']; decide
    · refine ⟨Equiv.swap 1 2, fun i => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; simp
      · rw [Equiv.swap_apply_left, ← idx_eq, v']; decide
      · rw [Equiv.swap_apply_right, ← idx_eq, u]; decide
  refine ⟨k 0, σ, v ∘ σ, fun i => hv (σ i), fun i j => ?_⟩
  have h := contact (σ i) j
  have hs := hσ i
  dsimp
  rw [h.1, h.2]
  constructor <;> omega

/-- Every vertex of an inscribed nonagon is on exactly one cube face. -/
theorem nonagon_unique_face {P : RegPoly 9} (hP : Inscribed P) (j : ℤ) :
    ∃! f : Face, OnFace f (P.vertex j) := by
  obtain ⟨k,σ,v,hv,hpat⟩ := nonagon_face_pattern hP
  obtain ⟨f,hf⟩ := hP.1 j
  refine ⟨f,hf,?_⟩
  intro g hg
  have on (f : Face) (hf : OnFace f (P.vertex j)) :
      let i := σ.symm f.axis
      (j-(k+3*(i.val : ℤ)))%9=0 ∨ (j-(k+3*(i.val : ℤ)))%9=1 ∨ (j-(k+3*(i.val : ℤ)))%9=5 := by
    let i := σ.symm f.axis
    have he : σ i = f.axis := σ.apply_symm_apply f.axis
    have h : P.vertex j (σ i) = v i ∨ P.vertex j (σ i) = 1-v i := by
      rw [he,hf.2]
      rcases hv i with ha | ha <;> rcases face_level_cases f with hb | hb <;> norm_num [ha,hb]
    rw [(hpat i j).1,(hpat i j).2] at h
    exact h.elim (fun a => a.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)
  have hi := on f hf; have hj := on g hg
  have ha : σ.symm f.axis = σ.symm g.axis := by
    generalize σ.symm f.axis = a at hi ⊢
    generalize σ.symm g.axis = b at hj ⊢
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      first | rfl | (norm_num at hi hj; omega)
  have he := σ.symm.injective ha
  apply face_eq_of_axis_level he.symm
  rw [← hg.2,← hf.2,he]

/-- Consecutive runs of distinct faces in a cyclic vertex traversal, linearized
at the first vertex of one of those runs. -/
def FaceRuns (word : List Face) (counts : List ℕ) : Prop :=
  ∃ faces : List Face, faces.Nodup ∧ faces.length = counts.length ∧
    word = (faces.zip counts).flatMap (fun (f, m) => List.replicate m f)

/-- The assigned vertex counts on opposite-face pairs, for an arbitrary assignment. -/
theorem heptagon_assigned_axis_counts {P : RegPoly 7} (hP : Inscribed P)
    (f : ℤ → Face) (hf : ∀ j, OnFace (f j) (P.vertex j)) :
    let count := fun i : Fin 3 => ((Finset.Ico (0 : ℤ) 7).filter (fun j => (f j).axis = i)).card
    ∃ i : Fin 3, count i = 3 ∧
      ((∃ j : Fin 3, i ≠ j ∧ count j = 3 ∧ ∀ t, t ≠ i → t ≠ j → count t = 1) ∨
        (∀ j, j ≠ i → count j = 2)) := by
  classical
  intro count
  have sum : ∑ i : Fin 3, count i = 7 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.Ico (0 : ℤ) 7)
      (t := Finset.univ) (f := fun j => (f j).axis) (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have bound (i : Fin 3) : count i ≤ 3 := by
    exact (assignment_card_le f hf i).trans (odd_pair_card_le_three hP ⟨3, by decide⟩ i)
  rw [Fin.sum_univ_three] at sum
  have b0 := bound 0; have b1 := bound 1; have b2 := bound 2
  have h : count 0 = 3 ∨ count 1 = 3 ∨ count 2 = 3 := by omega
  rcases h with h | h | h
  · refine ⟨0, h, ?_⟩
    by_cases h1 : count 1 = 3
    · exact Or.inl ⟨1, by decide, h1, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    by_cases h2 : count 2 = 3
    · exact Or.inl ⟨2, by decide, h2, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    exact Or.inr (by intro j hj; rcases fin3_cases j with rfl | rfl | rfl <;> omega)
  · refine ⟨1, h, ?_⟩
    by_cases h0 : count 0 = 3
    · exact Or.inl ⟨0, by decide, h0, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    by_cases h2 : count 2 = 3
    · exact Or.inl ⟨2, by decide, h2, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    exact Or.inr (by intro j hj; rcases fin3_cases j with rfl | rfl | rfl <;> omega)
  · refine ⟨2, h, ?_⟩
    by_cases h0 : count 0 = 3
    · exact Or.inl ⟨0, by decide, h0, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    by_cases h1 : count 1 = 3
    · exact Or.inl ⟨1, by decide, h1, by intro t hi hj; rcases fin3_cases t with rfl | rfl | rfl <;> omega⟩
    exact Or.inr (by intro j hj; rcases fin3_cases j with rfl | rfl | rfl <;> omega)

/-- Face labels along one seven-vertex traversal starting at index `k`. -/
def heptFaceWord (f : ℤ → Face) (k : ℤ) : List Face :=
  [f k, f (k+1), f (k+2), f (k+3), f (k+4), f (k+5), f (k+6)]

set_option maxHeartbeats 1500000 in
/-- The heptagon face patterns for every single-face assignment, including an
arbitrary choice at a vertex shared by two faces. -/
theorem heptagon_face_pattern {P : RegPoly 7} (hP : Inscribed P)
    (f : ℤ → Face) (hf : ∀ j, OnFace (f j) (P.vertex j))
    (hperiod : ∀ j, f (j % 7) = f j) :
    ∃ k : ℤ, let word := heptFaceWord f k
      FaceRuns word [1,2,2,2] ∨ FaceRuns word [1,1,1,2,2] ∨ FaceRuns word [1,1,1,1,1,2] := by
  classical
  obtain ⟨i, hi, -⟩ := heptagon_assigned_axis_counts hP f hf
  let S := (Finset.Ico (0 : ℤ) 7).filter (fun j => (f j).axis = i)
  change S.card = 3 at hi
  have hcard : S.card ≤ _ := assignment_card_le f hf i
  have bound := odd_pair_card_le_three hP (show Odd 7 from ⟨3, by decide⟩) i
  have h3 : (faceSet P i 0).card + (faceSet P i 1).card = 3 := by omega
  obtain ⟨k, l, hl, h0, h1, h4⟩ := odd_axis_edge_vertex (m := 3) (by decide) (by decide) hP i h3
  have hS : S = faceSet P i 0 ∪ faceSet P i 1 := by
    apply Finset.eq_of_subset_of_card_le _ ((Finset.card_union_le _ _).trans (by change _ ≤ S.card; omega))
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    have hv := (hf j).2
    rw [hji] at hv
    rcases face_level_cases (f j) with h | h
    · exact Finset.mem_union_left _ (mem_faceSet.mpr ⟨Finset.mem_Ico.mp hj, hv.trans h⟩)
    · exact Finset.mem_union_right _ (mem_faceSet.mpr ⟨Finset.mem_Ico.mp hj, hv.trans h⟩)
  have assigned (j : ℤ) (hj : Lv (P.vertex j i)) : (f j).axis = i := by
    have hin : j % 7 ∈ faceSet P i 0 ∪ faceSet P i 1 := by
      rcases hj with h | h
      · exact Finset.mem_union_left _ (on_axis_emod (by decide) P j i h)
      · exact Finset.mem_union_right _ (on_axis_emod (by decide) P j i h)
    rw [← hS] at hin
    simpa only [hperiod] using (Finset.mem_filter.mp hin).2
  let g (j : ℤ) := f (k+j)
  have gi0 : (g 0).axis = i := by simpa [g] using assigned k (h0 ▸ hl)
  have gi1 : (g 1).axis = i := assigned (k+1) (h1 ▸ hl)
  have gi4 : (g 4).axis = i := by
    apply assigned
    have h4' : P.vertex (k+4) i = 1-l := by convert h4 using 2 <;> norm_num <;> ring
    unfold Lv
    rw [h4']
    rcases hl with rfl | rfl <;> norm_num
  have active (j : ℤ) (hj : j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6) : (g j).axis ≠ i := by
    intro e
    have v := (hf (k+j)).2
    change (f (k+j)).axis = i at e
    rw [e] at v
    have h : P.vertex (k+j) i = l ∨ P.vertex (k+j) i = 1-l := by
      rcases face_level_cases (g j) with hv | hv <;> rcases hl with hl | hl <;>
        change (f (k+j)).level = _ at hv <;> rw [hv] at v <;> rw [hl] <;> norm_num <;> tauto
    obtain ⟨a,b⟩ := odd_axis_contacts_iff (m := 3) (by decide) (by decide) hP i k hl h0 h1 h4 (k+j)
    rw [a,b] at h
    norm_num at h
    omega
  have g0eq : g 0 = g 1 := by
    apply face_eq_of_axis_level (gi0.trans gi1.symm)
    have a := (hf (k+0)).2; have b := (hf (k+1)).2
    change P.vertex (k+0) (g 0).axis = (g 0).level at a
    change P.vertex (k+1) (g 1).axis = (g 1).level at b
    rw [gi0, add_zero, h0] at a; rw [gi1, h1] at b
    exact a.symm.trans b
  have g04 : g 0 ≠ g 4 := by
    intro e
    have a := (hf (k+0)).2; have b := (hf (k+4)).2
    change P.vertex (k+0) (g 0).axis = (g 0).level at a
    change P.vertex (k+4) (g 4).axis = (g 4).level at b
    rw [gi0, add_zero, h0, e] at a; rw [gi4] at b
    have h4' : P.vertex (k+4) i = 1-l := by convert h4 using 2 <;> norm_num <;> ring
    rw [h4', ← a] at b
    rcases hl with rfl | rfl <;> norm_num at b
  have pair (u v : ℤ) (e : (g u).axis = (g v).axis) :
      (g u = g v ∧ (u-v) % 7 ∈ ({0, 1, 6} : Finset ℤ)) ∨
      (g u ≠ g v ∧ (u-v) % 7 ∈ ({3, 4} : Finset ℤ)) := by
    have a := (hf (k+u)).2; have b := (hf (k+v)).2
    change P.vertex (k+u) (g u).axis = (g u).level at a
    change P.vertex (k+v) (g v).axis = (g v).level at b
    rw [← e] at b
    have al : Lv (P.vertex (k+u) (g u).axis) := a ▸ face_level_cases (g u)
    have bl : Lv (P.vertex (k+v) (g u).axis) := b ▸ face_level_cases (g v)
    rcases hept_pair hP (g u).axis al bl with ⟨hv, m, hm, hm'⟩ | ⟨ha, hb, m, hm, hm'⟩ | ⟨ha, hb, m, hm, hm'⟩
    · left
      refine ⟨face_eq_of_axis_level e (a.symm.trans (hv.trans b)), ?_⟩
      simp; omega
    · right
      refine ⟨fun h => ?_, ?_⟩
      · rw [ha, h] at a; rw [hb, ← a] at b; norm_num at b
      · simp; omega
    · right
      refine ⟨fun h => ?_, ?_⟩
      · rw [ha, h] at a; rw [hb, ← a] at b; norm_num at b
      · simp; omega
  have diff (u v : ℤ) (h : (g u).axis ≠ (g v).axis) : g u ≠ g v :=
    fun e => h (congrArg Face.axis e)
  have h2 := active 2 (by decide); have h3 := active 3 (by decide)
  have h5 := active 5 (by decide); have h6 := active 6 (by decide)
  have n35 : (g 3).axis ≠ (g 5).axis := by intro h; simpa using pair 3 5 h
  have e23 (h : (g 2).axis = (g 3).axis) : g 2 = g 3 := by simpa using pair 2 3 h
  have e56 (h : (g 5).axis = (g 6).axis) : g 5 = g 6 := by simpa using pair 5 6 h
  have n25 (h : (g 2).axis = (g 5).axis) : g 2 ≠ g 5 := by simpa using pair 2 5 h
  have n26 (h : (g 2).axis = (g 6).axis) : g 2 ≠ g 6 := by simpa using pair 2 6 h
  have n36 (h : (g 3).axis = (g 6).axis) : g 3 ≠ g 6 := by simpa using pair 3 6 h
  have two (j : ℤ) (hj : (g j).axis ≠ i) :
      (g j).axis = (g 3).axis ∨ (g j).axis = (g 5).axis := by
    exact (by decide : ∀ i a b x : Fin 3, a ≠ i → b ≠ i → a ≠ b → x ≠ i → x = a ∨ x = b)
      i (g 3).axis (g 5).axis (g j).axis h3 h5 n35 hj
  have wrap (j : ℤ) : f (k+(j+7)) = f (k+j) := by
    rw [← hperiod (k+(j+7)), ← hperiod (k+j), show (k+(j+7)) % 7 = (k+j) % 7 by omega]
  have w0 : f (k+7) = g 0 := by simpa [g] using wrap 0
  have w1 : f (k+8) = g 1 := by simpa [g] using wrap 1
  have w2 : f (k+9) = g 2 := by simpa [g] using wrap 2
  have w3 : f (k+10) = g 3 := by simpa [g] using wrap 3
  have word4 : heptFaceWord f (k+4) = [g 4,g 5,g 6,g 0,g 1,g 2,g 3] := by
    simp only [heptFaceWord, add_assoc, show (4+1 : ℤ) = 5 by decide,
      show (4+2 : ℤ) = 6 by decide, show (4+3 : ℤ) = 7 by decide,
      show (4+4 : ℤ) = 8 by decide, show (4+5 : ℤ) = 9 by decide,
      show (4+6 : ℤ) = 10 by decide, w0, w1, w2, w3, g]
  have word2 : heptFaceWord f (k+2) = [g 2,g 3,g 4,g 5,g 6,g 0,g 1] := by
    simp only [heptFaceWord, add_assoc, show (2+1 : ℤ) = 3 by decide,
      show (2+2 : ℤ) = 4 by decide, show (2+3 : ℤ) = 5 by decide,
      show (2+4 : ℤ) = 6 by decide, show (2+5 : ℤ) = 7 by decide,
      show (2+6 : ℤ) = 8 by decide, w0, w1, g]
  have apart (j : ℤ) (h : (g j).axis ≠ i) : g j ≠ g 0 ∧ g j ≠ g 4 :=
    ⟨diff _ _ (gi0 ▸ h), diff _ _ (gi4 ▸ h)⟩
  obtain ⟨d20,d24⟩ := apart 2 h2
  obtain ⟨d30,d34⟩ := apart 3 h3
  obtain ⟨d50,d54⟩ := apart 5 h5
  obtain ⟨d60,d64⟩ := apart 6 h6
  have d35 := diff 3 5 n35
  rcases two 2 h2 with a | a <;> rcases two 6 h6 with b | b
  · have d26 := n26 (a.trans b.symm)
    have d56 := diff 5 6 (by rw [b]; exact n35.symm)
    refine ⟨k+4, Or.inr (Or.inl ⟨[g 4,g 5,g 6,g 0,g 2], ?_, rfl, ?_⟩)⟩
    · simp [g04.symm, d54.symm, d64.symm, d24.symm, d50, d60, d20.symm, d56, d26.symm,
        diff 5 2 (by rw [a]; exact n35.symm)]
    · simp [word4, ← g0eq, ← e23 a]
  · refine ⟨k+4, Or.inl ⟨[g 4,g 5,g 0,g 2], ?_, rfl, ?_⟩⟩
    · simp [g04.symm, d54.symm, d24.symm, d50, d20.symm, diff 5 2 (by rw [a]; exact n35.symm)]
    · simp [word4, ← g0eq, ← e23 a, ← e56 b.symm]
  · have d25 := n25 a
    have d36 := n36 b.symm
    have d23 := diff 2 3 (by rw [a]; exact n35.symm)
    have d26 := diff 2 6 (by rw [a,b]; exact n35.symm)
    have d56 := diff 5 6 (by rw [b]; exact n35.symm)
    refine ⟨k+2, Or.inr (Or.inr ⟨[g 2,g 3,g 4,g 5,g 6,g 0], ?_, rfl, ?_⟩)⟩
    · simp [d23, d24, d25, d26, d20, d34, d35, d36, d30, d54.symm, d64.symm,
        g04.symm, d56, d50, d60]
    · simp [word2, ← g0eq]
  · have d26 := n26 (a.trans b.symm)
    have d23 := diff 2 3 (by rw [a]; exact n35.symm)
    refine ⟨k+2, Or.inr (Or.inl ⟨[g 2,g 3,g 4,g 5,g 0], ?_, rfl, ?_⟩)⟩
    · simp [d23, d24, n25 a, d20, d34, d35, d30, d54.symm, g04.symm, d50]
    · simp [word2, ← g0eq, ← e56 b.symm]

end NgonsOnCube
