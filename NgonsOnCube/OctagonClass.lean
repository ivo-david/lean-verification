import NgonsOnCube.OctagonCore

/-!
# The octagon theorem (Sec. 10, appendix `app:octagons`)

1. `oct_full_axis`: some axis holds two opposite edges `{V_k, V_{k+1}}` (top) and
   `{V_{k+4}, V_{k+5}}` (bottom). Each pair of opposite faces holds at most two vertices
   or exactly four (line 3360), and `8 > 3·2`.
2. `RegPoly.shift`: re-indexing the vertices does not change the polygon, so `k = 0`.
3. The coordinates at the eight vertices are explicit. The full axis is
   `(c, a, b) = (½, ½, (√2−1)/2)`, the vertices `V₂, V₃, V₆, V₇` lie on faces of the other
   two axes, and `oct_core` yields `R² = 1 − √2/2` or `R = cos(π/8) + 1/√2 − 1`.
4. `octagons`: the side is `√2 − 1` or `(√2 + √(2+√2) − 3√(2−√2))/2`, and both occur.
-/

noncomputable section

open Real Set

namespace NgonsOnCube

/-! ### Re-indexing -/

/-- The polygon with vertex `j` equal to vertex `j + k` of `P`. -/
def RegPoly.shift {n : ℕ} (P : RegPoly n) (k : ℤ) : RegPoly n :=
  RegPoly.ofFrame n P.c P.a P.b P.R P.R_pos P.a_sq P.b_sq P.ab (RegPoly.angle n k)

lemma RegPoly.shift_vertex {n : ℕ} (P : RegPoly n) (k j : ℤ) :
    (P.shift k).vertex j = P.vertex (j + k) := by
  funext i
  rw [RegPoly.shift, RegPoly.ofFrame_vertex, RegPoly.vertex_apply]
  congr 2 <;> congr 1 <;> unfold RegPoly.angle <;> push_cast <;> ring_nf

lemma RegPoly.shift_side {n : ℕ} (P : RegPoly n) (k : ℤ) : (P.shift k).side = P.side := rfl

lemma RegPoly.shift_inscribed {n : ℕ} {P : RegPoly n} (hP : Inscribed P) (k : ℤ) :
    Inscribed (P.shift k) := by
  refine ⟨fun j => by rw [RegPoly.shift_vertex]; exact hP.1 _, ?_⟩
  rintro ⟨f, hf⟩
  apply hP.2
  refine ⟨f, fun j => ?_⟩
  have := hf (j - k)
  rwa [RegPoly.shift_vertex, sub_add_cancel] at this

/-! ### A full axis -/

lemma oct_cos_offsets :
    cos (2 * π * (-(1 / 2) : ℝ) / 8) = cos (π / 8) ∧ cos (2 * π * (1 / 2 : ℝ) / 8) = cos (π / 8) ∧
    cos (2 * π * (7 / 2 : ℝ) / 8) = -cos (π / 8) ∧ cos (2 * π * (9 / 2 : ℝ) / 8) = -cos (π / 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * π * (-(1 / 2) : ℝ) / 8 = -(π / 8) by ring, cos_neg]
  · ring_nf
  · rw [show 2 * π * (7 / 2 : ℝ) / 8 = π - π / 8 by ring, cos_pi_sub]
  · rw [show 2 * π * (9 / 2 : ℝ) / 8 = π / 8 + π by ring, cos_add_pi]

/-- **Some axis holds two opposite edges** (lines 3360–3365). -/
theorem oct_full_axis {P : RegPoly 8} (hP : Inscribed P) :
    ∃ i : Fin 3, ∃ k : ℤ, P.vertex k i = 1 ∧ P.vertex (k + 1) i = 1 ∧
      P.vertex (k + 4) i = 0 ∧ P.vertex (k + 5) i = 0 := by
  have hn : (0 : ℕ) < 8 := by norm_num
  have hsum := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at hsum
  have L := fun i => card_face_le_two hn hP i (Or.inl rfl)
  have U := fun i => card_face_le_two hn hP i (Or.inr rfl)
  -- an axis with (≥2 on one face and ≥1 on the other)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (2 ≤ (faceSet P i 1).card ∧ 1 ≤ (faceSet P i 0).card) ∨
      (2 ≤ (faceSet P i 0).card ∧ 1 ≤ (faceSet P i 1).card) := by
    by_contra h
    push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have := L 0; have := L 1; have := L 2; have := U 0; have := U 1; have := U 2
    omega
  refine ⟨i, ?_⟩
  have hM : 0 < P.a i ^ 2 + P.b i ^ 2 :=
    coeffs_pos_of_card hP (Or.inr rfl) (by rcases hi with h | h <;> omega)
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  -- the peak `z` is a half-integer `k + 1/2`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z = k + 1 / 2 := by
    rcases hi with h | h
    · exact half_of_two_le_card _ (h.1.trans c1)
    · obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.1.trans c0)
      exact ⟨k - 4, by push_cast; linarith⟩
  obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by rcases hi with h | h <;> omega :
    0 < (faceSet P i 1).card)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by rcases hi with h | h <;> omega :
    0 < (faceSet P i 0).card)
  obtain ⟨q1, hq1⟩ := near_of_mem_top hn hP hM hz hj1
  obtain ⟨q0, hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  have v1 := (mem_faceSet.1 hj1).2
  have v0 := (mem_faceSet.1 hj0).2
  have e1 := cos_of_near_half hn hk hq1
  have hw4 : z + ((8 : ℕ) : ℝ) / 2 = ((k + 4 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
  have e0 := cos_of_near_half hn hw4 hq0
  rw [hz, e1] at v1
  rw [hz, cos_shift_half hn, e0] at v0
  obtain ⟨o1, o2, o3, o4⟩ := oct_cos_offsets
  simp only [Nat.cast_ofNat] at v1 v0 hz
  refine ⟨k, ?_, ?_, ?_, ?_⟩ <;> rw [hz, hk] <;> push_cast
  · rw [show (k : ℝ) - (k + 1 / 2) = -(1 / 2) by ring, o1]; linarith
  · rw [show (k : ℝ) + 1 - (k + 1 / 2) = 1 / 2 by ring, o2]; linarith
  · rw [show (k : ℝ) + 4 - (k + 1 / 2) = 7 / 2 by ring, o3]; linarith
  · rw [show (k : ℝ) + 5 - (k + 1 / 2) = 9 / 2 by ring, o4]; linarith

/-! ### Coordinates at the eight vertices -/

lemma oct_vals (Q : RegPoly 8) (i : Fin 3) :
    Q.vertex 0 i = Q.c i + Q.a i ∧
    Q.vertex 1 i = Q.c i + (Q.a i + Q.b i) * (√2 / 2) ∧
    Q.vertex 2 i = Q.c i + Q.b i ∧
    Q.vertex 3 i = Q.c i + (Q.b i - Q.a i) * (√2 / 2) ∧
    Q.vertex 4 i = Q.c i - Q.a i ∧
    Q.vertex 5 i = Q.c i - (Q.a i + Q.b i) * (√2 / 2) ∧
    Q.vertex 6 i = Q.c i - Q.b i ∧
    Q.vertex 7 i = Q.c i - (Q.b i - Q.a i) * (√2 / 2) := by
  have e : ∀ j : ℤ, RegPoly.angle 8 j = j * (π / 4) := fun j => by
    unfold RegPoly.angle; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [RegPoly.vertex_apply, e] <;> push_cast
  · simp
  · rw [one_mul, cos_pi_div_four, sin_pi_div_four]; ring
  · rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two]; ring
  · rw [show (3 : ℝ) * (π / 4) = π - π / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
      sin_pi_div_four]; ring
  · rw [show (4 : ℝ) * (π / 4) = π by ring, cos_pi, sin_pi]; ring
  · rw [show (5 : ℝ) * (π / 4) = π / 4 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_four,
      sin_pi_div_four]; ring
  · rw [show (6 : ℝ) * (π / 4) = π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
      sin_pi_div_two]; ring
  · rw [show (7 : ℝ) * (π / 4) = -(π / 4) + 2 * π by ring, cos_add_two_pi, sin_add_two_pi,
      cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]; ring

lemma oct_axis_OB {Q : RegPoly 8} (hQ : Inscribed Q) (i : Fin 3) :
    OB (Q.c i) (Q.a i) (Q.b i) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := oct_vals Q i
  have h := fun j : ℤ => (inCube_vertex hQ j) i
  obtain ⟨a0, b0⟩ := h 0; obtain ⟨a1, b1⟩ := h 1; obtain ⟨a2, b2⟩ := h 2
  obtain ⟨a3, b3⟩ := h 3; obtain ⟨a4, b4⟩ := h 4; obtain ⟨a5, b5⟩ := h 5
  obtain ⟨a6, b6⟩ := h 6; obtain ⟨a7, b7⟩ := h 7
  rw [v0] at a0 b0; rw [v1] at a1 b1; rw [v2] at a2 b2; rw [v3] at a3 b3
  rw [v4] at a4 b4; rw [v5] at a5 b5; rw [v6] at a6 b6; rw [v7] at a7 b7
  exact ⟨a0, b0, a4, b4, a2, b2, a6, b6, a1, b1, a5, b5, a3, b3, a7, b7⟩

lemma oct_axis_ND {Q : RegPoly 8} (hQ : Inscribed Q) (i : Fin 3) :
    ND (Q.c i) (Q.a i) (Q.b i) := by
  intro ha hb
  have hconst : ∀ j, Q.vertex j i = Q.c i := by
    intro j; rw [RegPoly.vertex_apply, ha, hb]; ring
  constructor
  · intro hc; apply hQ.2
    exact ⟨⟨i, false⟩, fun j => ⟨inCube_vertex hQ j, by simp [Face.level, hconst, hc]⟩⟩
  · intro hc; apply hQ.2
    exact ⟨⟨i, true⟩, fun j => ⟨inCube_vertex hQ j, by simp [Face.level, hconst, hc]⟩⟩

lemma oct_cover {Q : RegPoly 8} (hQ : Inscribed Q) (j : ℤ) : ∃ i : Fin 3, Lv (Q.vertex j i) := by
  obtain ⟨f, -, hf⟩ := hQ.1 j
  refine ⟨f.axis, ?_⟩
  unfold Face.level at hf
  split at hf
  · exact Or.inr hf
  · exact Or.inl hf

/-- Reduction to `oct_core`, for a given labelling `i0, X, Y` of the axes. -/
lemma oct_reduce {Q : RegPoly 8} (hQ : Inscribed Q) (i0 X Y : Fin 3)
    (hdot : ∀ u v : Pt, dot u v = u i0 * v i0 + u X * v X + u Y * v Y)
    (hall : ∀ i : Fin 3, i = i0 ∨ i = X ∨ i = Y)
    (h0 : Q.vertex 0 i0 = 1) (h1 : Q.vertex 1 i0 = 1) (h4 : Q.vertex 4 i0 = 0) :
    Q.R ^ 2 = 1 - √2 / 2 ∨ Q.R ^ 2 = oct6R ^ 2 := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := oct_vals Q i0
  rw [v0] at h0; rw [v1] at h1; rw [v4] at h4
  have hc : Q.c i0 = 1 / 2 := by linarith
  have ha : Q.a i0 = 1 / 2 := by linarith
  have hb : Q.b i0 = √2 / 2 - 1 / 2 := by
    rw [hc, ha] at h1; nlinarith
  -- the full axis does not hold V₂, V₃, V₆, V₇
  have n2 : ¬ Lv (Q.vertex 2 i0) := by
    rw [v2, hc, hb]; rintro (h | h) <;> linarith
  have n3 : ¬ Lv (Q.vertex 3 i0) := by
    rw [v3, hc, hb, ha]; rintro (h | h) <;> nlinarith
  have n6 : ¬ Lv (Q.vertex 6 i0) := by
    rw [v6, hc, hb]; rintro (h | h) <;> linarith
  have n7 : ¬ Lv (Q.vertex 7 i0) := by
    rw [v7, hc, hb, ha]; rintro (h | h) <;> nlinarith
  have cov : ∀ j : ℤ, ¬ Lv (Q.vertex j i0) → Lv (Q.vertex j X) ∨ Lv (Q.vertex j Y) := by
    intro j hn
    obtain ⟨i, hi⟩ := oct_cover hQ j
    rcases hall i with rfl | rfl | rfl
    · exact absurd hi hn
    · exact Or.inl hi
    · exact Or.inr hi
  have VX := oct_vals Q X
  have VY := oct_vals Q Y
  have c2 := cov 2 n2; have c3 := cov 3 n3; have c6 := cov 6 n6; have c7 := cov 7 n7
  rw [VX.2.2.1, VY.2.2.1] at c2
  rw [VX.2.2.2.1, VY.2.2.2.1] at c3
  rw [VX.2.2.2.2.2.2.1, VY.2.2.2.2.2.2.1] at c6
  rw [VX.2.2.2.2.2.2.2, VY.2.2.2.2.2.2.2] at c7
  have hA := Q.a_sq; have hB := Q.b_sq; have hAB := Q.ab
  rw [hdot] at hA hB hAB
  rw [ha] at hA hAB; rw [hb] at hB hAB
  have E1 : (√2 - 1) / 2 + (Q.a X ^ 2 - Q.b X ^ 2) + (Q.a Y ^ 2 - Q.b Y ^ 2) = 0 := by
    linear_combination hA - hB + (1 / 4) * r2
  have E2 : (√2 - 1) / 4 + Q.a X * Q.b X + Q.a Y * Q.b Y = 0 := by
    linear_combination hAB
  rcases oct_core (oct_axis_OB hQ X) (oct_axis_OB hQ Y) (oct_axis_ND hQ X) (oct_axis_ND hQ Y)
    c2 c6 c3 c7 E1 E2 with h | h
  · left; linear_combination -hA + h
  · right; linear_combination -hA + h

/-- The side from `R`. -/
lemma oct_side_of_R (Q : RegPoly 8) (h : Q.R ^ 2 = 1 - √2 / 2 ∨ Q.R ^ 2 = oct6R ^ 2) :
    Q.side = sOct4 ∨ Q.side = sOct6 := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  have hR := Q.R_pos
  have hs := s8_sq
  have hs0 := s8_pos
  have hside : Q.side = 2 * Q.R * sin (π / 8) := by
    unfold RegPoly.side; rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
  rcases h with h | h
  · left
    have hpos : 0 ≤ sOct4 := by unfold sOct4; linarith
    refine (pow_left_inj₀ (by rw [hside]; positivity) hpos two_ne_zero).1 ?_
    rw [hside, mul_pow, mul_pow, h, hs]; unfold sOct4
    linear_combination (-1 / 2) * r2
  · right
    have h6 : 0 < oct6R := oct6R_pos
    have hRe : Q.R = oct6R := (pow_left_inj₀ hR.le h6.le two_ne_zero).1 h
    rw [hside, hRe, ← oct6Poly_side]
    simp only [RegPoly.side, oct6Poly, RegPoly.ofFrame_R]
    rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]

/-- **The octagon theorem** (Sec. 10, line 2673). -/
theorem octagons : Claim.octagons := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨i0, k, h0, h1, h4, -⟩ := oct_full_axis hP
    have hQ := RegPoly.shift_inscribed hP k
    have e := RegPoly.shift_vertex P k
    rw [← RegPoly.shift_side P k]
    apply oct_side_of_R
    have g0 : (P.shift k).vertex 0 i0 = 1 := by rw [e]; simpa [add_comm] using h0
    have g1 : (P.shift k).vertex 1 i0 = 1 := by rw [e]; simpa [add_comm] using h1
    have g4 : (P.shift k).vertex 4 i0 = 0 := by rw [e]; simpa [add_comm] using h4
    fin_cases i0
    · exact oct_reduce hQ 0 1 2 (fun u v => by simp [dot]) (by decide) g0 g1 g4
    · exact oct_reduce hQ 1 0 2 (fun u v => by simp [dot]; ring) (by decide) g0 g1 g4
    · exact oct_reduce hQ 2 0 1 (fun u v => by simp [dot]; ring) (by decide) g0 g1 g4
  · rintro (rfl | rfl)
    · exact oct4_mem
    · exact oct6_mem

/-- **Table 1, `n = 8`.** -/
theorem table8 : Claim.table8 := octagons

/-! ### The whole octagon section -/

private def BothOctWalls (c a b : ℝ) : Prop :=
  ∀ v : ℝ, Lv v → v=c+b ∨ v=c-b ∨ v=c+(b-a)*(√2/2) ∨ v=c-(b-a)*(√2/2)

private lemma oct_core_section_from_opposite {cX aX bX cY aY bY : ℝ}
    (hX : OB cX aX bX) (hY : OB cY aY bY) (nX : ND cX aX bX) (nY : ND cY aY bY)
    (h2 : Lv (cX+bX)) (h6 : Lv (cX-bX))
    (c3 : Lv (cX+(bX-aX)*(√2/2)) ∨ Lv (cY+(bY-aY)*(√2/2)))
    (c7 : Lv (cX-(bX-aX)*(√2/2)) ∨ Lv (cY-(bY-aY)*(√2/2)))
    (E1 : (√2-1)/2+(aX^2-bX^2)+(aY^2-bY^2)=0)
    (E2 : (√2-1)/4+aX*bX+aY*bY=0) :
    (aX=bX*(1-√2) ∧ aY=bY*(1-√2)) ∨
      ((cX=1/2 ∧ BothOctWalls cX aX bX) ∧ (cY=1/2 ∧ BothOctWalls cY aY bY)) := by
  obtain ⟨hc,hb⟩ := ax_26 hX nX h2 h6
  by_cases h37 : Lv (cX+(bX-aX)*(√2/2)) ∨ Lv (cX-(bX-aX)*(√2/2))
  · have ha := ax_full hX hc hb h37
    have hb2 : bX^2=1/4 := by rcases hb with h | h <;> rw [h] <;> norm_num
    exact Or.inl ⟨ha,frame_full ha hb2 E1 E2⟩
  · push Not at h37
    obtain ⟨hy,hby⟩ := ax_37 hY nY (c3.resolve_left h37.1) (c7.resolve_left h37.2)
    refine Or.inr ⟨⟨hc,?_⟩,⟨hy,?_⟩⟩
    · intro v hv
      rcases hv with hv | hv <;> rcases hb with hb | hb <;> norm_num [hv,hb,hc]
    · intro v hv
      rcases hv with hv | hv <;> rcases hby with hb | hb <;> norm_num [hv,hb,hy]

private lemma oct_core_section {cX aX bX cY aY bY : ℝ}
    (hX : OB cX aX bX) (hY : OB cY aY bY) (nX : ND cX aX bX) (nY : ND cY aY bY)
    (c2 : Lv (cX+bX) ∨ Lv (cY+bY)) (c6 : Lv (cX-bX) ∨ Lv (cY-bY))
    (c3 : Lv (cX+(bX-aX)*(√2/2)) ∨ Lv (cY+(bY-aY)*(√2/2)))
    (c7 : Lv (cX-(bX-aX)*(√2/2)) ∨ Lv (cY-(bY-aY)*(√2/2)))
    (E1 : (√2-1)/2+(aX^2-bX^2)+(aY^2-bY^2)=0)
    (E2 : (√2-1)/4+aX*bX+aY*bY=0) :
    (aX=bX*(1-√2) ∧ aY=bY*(1-√2)) ∨
      ((cX=1/2 ∧ BothOctWalls cX aX bX) ∧ (cY=1/2 ∧ BothOctWalls cY aY bY)) := by
  by_cases A : Lv (cX+bX) ∧ Lv (cX-bX)
  · exact oct_core_section_from_opposite hX hY nX nY A.1 A.2 c3 c7 E1 E2
  by_cases B : Lv (cY+bY) ∧ Lv (cY-bY)
  · rcases oct_core_section_from_opposite hY hX nY nX B.1 B.2 c3.symm c7.symm
      (by linarith) (by linarith) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have C : ¬ (Lv (cX+(bX-aX)*(√2/2)) ∧ Lv (cX-(bX-aX)*(√2/2))) := by
    rintro ⟨h3,h7⟩
    apply A
    refine ax_37_26 hX nX h3 h7 ?_
    by_contra hn; push Not at hn
    exact B ⟨c2.resolve_left hn.1,c6.resolve_left hn.2⟩
  have D : ¬ (Lv (cY+(bY-aY)*(√2/2)) ∧ Lv (cY-(bY-aY)*(√2/2))) := by
    rintro ⟨h3,h7⟩
    apply B
    refine ax_37_26 hY nY h3 h7 ?_
    by_contra hn; push Not at hn
    exact A ⟨c2.resolve_right hn.1,c6.resolve_right hn.2⟩
  rcases c2 with x2 | y2 <;> rcases c6 with x6 | y6 <;> rcases c3 with x3 | y3 <;> rcases c7 with x7 | y7
  all_goals try first
    | exact absurd ⟨‹_›,‹_›⟩ A
    | exact absurd ⟨‹_›,‹_›⟩ B
    | exact absurd ⟨‹_›,‹_›⟩ C
    | exact absurd ⟨‹_›,‹_›⟩ D
  · exact Or.inl ⟨ax_23 hX x2 x3 (fun h => A ⟨x2,h⟩), ax_67 hY y6 y7 (fun h => B ⟨h,y6⟩)⟩
  · exact (ax_27 hX nX x2 x7 (fun h => A ⟨x2,h⟩)).elim
  · exact (ax_36 hX nX x3 x6 (fun h => A ⟨h,x6⟩)).elim
  · exact Or.inl ⟨ax_67 hX x6 x7 (fun h => A ⟨h,x6⟩), ax_23 hY y2 y3 (fun h => B ⟨y2,h⟩)⟩

private lemma oct_section_frame {P : RegPoly 8} (hP : Inscribed P) (i X Y : Fin 3)
    (hdot : ∀ u v : Pt, dot u v = u i*v i + u X*v X + u Y*v Y)
    (hall : ∀ t : Fin 3, t=i ∨ t=X ∨ t=Y)
    (p0 : P.vertex 0 i=1) (p1 : P.vertex 1 i=1) (p4 : P.vertex 4 i=0) :
    P.c i=1/2 ∧ P.a i=1/2 ∧ P.b i= (√2-1)/2 ∧
    ((∀ l, l ≠ i → P.a l=P.b l*(1-√2)) ∨
      (P.c=(1/2 : ℝ) • (1 : Pt) ∧ ∀ f : Face, ∃ j, OnFace f (P.vertex j))) := by
  obtain ⟨r2,r1,r3⟩ := r_facts
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := oct_vals P i
  rw [v0] at p0; rw [v1] at p1; rw [v4] at p4
  have hc : P.c i=1/2 := by linarith
  have ha : P.a i=1/2 := by linarith
  have hb : P.b i=(√2-1)/2 := by rw [hc,ha] at p1; nlinarith
  have n2 : ¬ Lv (P.vertex 2 i) := by rw [v2,hc,hb]; rintro (h | h) <;> linarith
  have n3 : ¬ Lv (P.vertex 3 i) := by rw [v3,hc,hb,ha]; rintro (h | h) <;> nlinarith
  have n6 : ¬ Lv (P.vertex 6 i) := by rw [v6,hc,hb]; rintro (h | h) <;> linarith
  have n7 : ¬ Lv (P.vertex 7 i) := by rw [v7,hc,hb,ha]; rintro (h | h) <;> nlinarith
  have cover (j : ℤ) (hj : ¬ Lv (P.vertex j i)) : Lv (P.vertex j X) ∨ Lv (P.vertex j Y) := by
    obtain ⟨l,hl⟩ := oct_cover hP j
    rcases hall l with rfl | rfl | rfl
    · exact absurd hl hj
    · exact Or.inl hl
    · exact Or.inr hl
  obtain ⟨_,_,x2,x3,_,_,x6,x7⟩ := oct_vals P X
  obtain ⟨_,_,y2,y3,_,_,y6,y7⟩ := oct_vals P Y
  have E1 : (√2-1)/2+(P.a X^2-P.b X^2)+(P.a Y^2-P.b Y^2)=0 := by
    have u := P.a_sq; have v := P.b_sq
    rw [hdot,ha] at u; rw [hdot,hb] at v
    linear_combination u-v+r2/4
  have E2 : (√2-1)/4+P.a X*P.b X+P.a Y*P.b Y=0 := by
    have u := P.ab; rw [hdot,ha,hb] at u
    linear_combination u
  have he := oct_core_section (oct_axis_OB hP X) (oct_axis_OB hP Y) (oct_axis_ND hP X) (oct_axis_ND hP Y)
    (by simpa only [← x2,← y2] using cover 2 n2) (by simpa only [← x6,← y6] using cover 6 n6)
    (by simpa only [← x3,← y3] using cover 3 n3) (by simpa only [← x7,← y7] using cover 7 n7) E1 E2
  refine ⟨hc,ha,hb,?_⟩
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · left; intro l hl
    rcases hall l with rfl | rfl | rfl
    · exact (hl rfl).elim
    · exact hx
    · exact hy
  · right
    refine ⟨?_,?_⟩
    · funext l
      change P.c l = (1/2 : ℝ) * 1
      rw [mul_one]
      rcases hall l with rfl | rfl | rfl
      · exact hc
      · exact hx.1
      · exact hy.1
    · intro f
      have level : Lv f.level := face_level_cases f
      have both (l : Fin 3) (he : f.axis=l) (hb : BothOctWalls (P.c l) (P.a l) (P.b l)) :
          ∃ j, OnFace f (P.vertex j) := by
        obtain ⟨_,_,a,b,_,_,c,d⟩ := oct_vals P l
        rcases hb _ level with h | h | h | h
        · exact ⟨2,inCube_vertex hP _,by rw [he,a,← h]⟩
        · exact ⟨6,inCube_vertex hP _,by rw [he,c,← h]⟩
        · exact ⟨3,inCube_vertex hP _,by rw [he,b,← h]⟩
        · exact ⟨7,inCube_vertex hP _,by rw [he,d,← h]⟩
      rcases hall f.axis with e | e | e
      · rcases level with h | h
        · exact ⟨4,inCube_vertex hP _,by rw [e,v4,p4,h]⟩
        · exact ⟨0,inCube_vertex hP _,by rw [e,v0,p0,h]⟩
      · exact both X e hx.2
      · exact both Y e hy.2

/-- Affine coordinates in the plane of a polygon. -/
def RegPoly.planePoint {n : ℕ} (P : RegPoly n) (x y : ℝ) : Pt := P.c + x • P.a + y • P.b

/-- The entire cube section in the plane spanned by the polygon frame. -/
def RegPoly.wholeSection {n : ℕ} (P : RegPoly n) : Set Pt :=
  {p | InCube p ∧ ∃ x y : ℝ, p = P.planePoint x y}

private def RegPoly.rotateFrame {n : ℕ} (P : RegPoly n) (θ : ℝ) : RegPoly n :=
  RegPoly.ofFrame n P.c P.a P.b P.R P.R_pos P.a_sq P.b_sq P.ab θ

private lemma rotated_planePoint {n : ℕ} (P : RegPoly n) (θ x y : ℝ) :
    (P.rotateFrame θ).planePoint x y = P.planePoint (x*cos θ-y*sin θ) (x*sin θ+y*cos θ) := by
  funext i
  simp [RegPoly.rotateFrame,RegPoly.planePoint,RegPoly.ofFrame]; ring

private lemma rotated_wholeSection {n : ℕ} (P : RegPoly n) (θ : ℝ) :
    (P.rotateFrame θ).wholeSection = P.wholeSection := by
  ext p; constructor <;> rintro ⟨hp,x,y,rfl⟩
  · exact ⟨hp,_,_,rotated_planePoint P θ x y⟩
  · refine ⟨hp,x*cos θ+y*sin θ,-x*sin θ+y*cos θ,?_⟩
    rw [rotated_planePoint]
    have h := sin_sq_add_cos_sq θ
    congr 1
    · linear_combination -x*h
    · linear_combination -y*h

private lemma strip_bound_of_contact {c B d y : ℝ} (hd : 0 < d) (hb : B ≠ 0)
    (up : Lv (c+d*B)) (other : 0 ≤ c-d*B ∧ c-d*B ≤ 1)
    (inb : 0 ≤ c+y*B ∧ c+y*B ≤ 1) : y ≤ d := by
  by_contra h; push Not at h
  rcases lt_or_gt_of_ne hb with hB | hB
  · have dB := mul_neg_of_pos_of_neg hd hB
    have uB := mul_neg_of_pos_of_neg (sub_pos.mpr h) hB
    rcases up with e | e <;> nlinarith only [e,dB,uB,other.2,inb.1]
  · have dB := mul_pos hd hB
    have uB := mul_pos (sub_pos.mpr h) hB
    rcases up with e | e <;> nlinarith only [e,dB,uB,other.1,inb.2]

set_option maxHeartbeats 1000000 in
private lemma oct_section_is_box_in_frame {P : RegPoly 8} (hP : Inscribed P) (i : Fin 3)
    (p0 : P.vertex 0 i=1) (p1 : P.vertex 1 i=1) (p4 : P.vertex 4 i=0)
    (hr : ∀ l, l ≠ i → P.a l=P.b l*(1-√2)) :
    2*cos (π/8)*P.R=1 ∧ ∀ x y, InCube ((P.rotateFrame (π/8)).planePoint x y) ↔
      |x| ≤ cos (π/8) ∧ |y| ≤ cos (π/8) := by
  let Q := P.rotateFrame (π/8)
  let C := cos (π/8)
  let S := sin (π/8)
  have Cpos : 0 < C := c8_pos
  have ss := sin_sq_add_cos_sq (π/8)
  have sq : S^2+C^2=1 := ss
  have norm {x y : ℝ} : Q.planePoint x y = P.planePoint (x*C-y*S) (x*S+y*C) :=
    rotated_planePoint P _ _ _
  have q0 : P.vertex 0 = Q.planePoint C (-S) := by
    rw [norm]; unfold RegPoly.vertex; rw [angle_zero,cos_zero,sin_zero]
    rw [show C*C-(-S)*S=1 by nlinarith only [sq],show C*S+(-S)*C=0 by ring]
    rfl
  have q2 : P.vertex 2 = Q.planePoint S C := by
    rw [norm]; unfold RegPoly.vertex
    rw [show RegPoly.angle 8 2 = π/2 by norm_num [RegPoly.angle]; ring,cos_pi_div_two,sin_pi_div_two]
    rw [show S*C-C*S=0 by ring,show S*S+C*C=1 by nlinarith only [sq]]
    rfl
  have q4 : P.vertex 4 = Q.planePoint (-C) S := by
    rw [norm]; unfold RegPoly.vertex
    rw [show RegPoly.angle 8 4 = π by norm_num [RegPoly.angle]; ring,cos_pi,sin_pi]
    rw [show -C*C-S*S= -1 by nlinarith only [sq],show -C*S+S*C=0 by ring]
    rfl
  have q6 : P.vertex 6 = Q.planePoint (-S) (-C) := by
    rw [norm]; unfold RegPoly.vertex
    rw [show RegPoly.angle 8 6 = π+π/2 by norm_num [RegPoly.angle]; ring,cos_add_pi_div_two,sin_add_pi_div_two,
      cos_pi,sin_pi,neg_zero]
    rw [show -S*C-(-C)*S=0 by ring,show -S*S+(-C)*C= -1 by nlinarith only [sq]]
    rfl
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := oct_vals P i
  rw [v0] at p0; rw [v1] at p1; rw [v4] at p4
  have c0 : P.c i=1/2 := by linarith
  have a0 : P.a i=1/2 := by linarith
  have b0 : P.b i=(√2-1)/2 := by
    rw [c0,a0] at p1
    linear_combination √2*p1-((1/2+P.b i)/2)*sqrt2_sq
  have vzero : Q.b i = 0 := by
    change -S*P.a i+C*P.b i=0
    rw [a0,b0]
    have hc : C=S*(√2+1) := c8_eq
    rw [hc]; linear_combination (S/2)*sqrt2_sq
  have uzero (l : Fin 3) (hl : l ≠ i) : Q.a l = 0 := by
    change C*P.a l+S*P.b l=0
    rw [hr l hl, show C=S*(√2+1) from c8_eq]
    linear_combination -(S*P.b l)*sqrt2_sq
  have eval (x y : ℝ) (l : Fin 3) : Q.planePoint x y l = P.c l+x*Q.a l+y*Q.b l := rfl
  have px0 : P.c i+C*Q.a i=1 := by
    have h := congrFun q0 i
    rw [v0,eval,vzero] at h
    linarith
  have px4 : P.c i-C*Q.a i=0 := by
    have h := congrFun q4 i
    rw [v4,eval,vzero,c0,a0] at h
    linarith
  have ux : 0 < Q.a i := by
    by_contra hn; push Not at hn
    have hnp := mul_nonpos_of_nonneg_of_nonpos Cpos.le hn
    linarith
  have radius : Q.a i=P.R := by
    apply (pow_left_inj₀ ux.le P.R_pos.le two_ne_zero).mp
    have hs : dot Q.a Q.a=P.R^2 := Q.a_sq
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa [dot,uzero 1 (by decide),uzero 2 (by decide),pow_two] using hs
    · simpa [dot,uzero 0 (by decide),uzero 2 (by decide),pow_two] using hs
    · simpa [dot,uzero 0 (by decide),uzero 1 (by decide),pow_two] using hs
  refine ⟨by rw [← radius]; change 2*C*Q.a i=1; linarith only [px0,px4],?_⟩
  have nin2 : ¬Lv (P.vertex 2 i) := by rw [v2,c0,b0]; rcases sqrt2_bounds with ⟨_,_⟩; rintro (h | h) <;> linarith
  have nin6 : ¬Lv (P.vertex 6 i) := by rw [v6,c0,b0]; rcases sqrt2_bounds with ⟨_,_⟩; rintro (h | h) <;> linarith
  obtain ⟨l,hl⟩ := oct_cover hP 2
  obtain ⟨m,hm⟩ := oct_cover hP 6
  have hli : l ≠ i := by rintro rfl; exact nin2 hl
  have hmi : m ≠ i := by rintro rfl; exact nin6 hm
  have bounds (l : Fin 3) (hl : l ≠ i) :
      (0 ≤ P.c l+C*Q.b l ∧ P.c l+C*Q.b l ≤ 1) ∧
      (0 ≤ P.c l+(-C)*Q.b l ∧ P.c l+(-C)*Q.b l ≤ 1) := by
    have a := inCube_vertex hP 2 l; have b := inCube_vertex hP 6 l
    rw [q2,eval,uzero l hl,mul_zero,add_zero] at a
    rw [q6,eval,uzero l hl,mul_zero,add_zero] at b
    exact ⟨a,b⟩
  have nonzero (l : Fin 3) (hli : l ≠ i) (j : ℤ) (lv : Lv (P.vertex j l)) : Q.b l ≠ 0 := by
    intro H
    have b : P.b l = 0 := by
      change -S*P.a l+C*P.b l=0 at H
      rw [hr l hli,show C=S*(√2+1) from c8_eq] at H
      have he : 2*√2*S*P.b l=0 := by linear_combination H
      exact (mul_eq_zero.mp he).resolve_left (by have hs : 0 < S := s8_pos; positivity)
    have al : P.a l=0 := by rw [hr l hli,b,zero_mul]
    simp only [RegPoly.vertex_apply,al,b,mul_zero,add_zero] at lv
    exact lv.elim (oct_axis_ND hP l al b).1 (oct_axis_ND hP l al b).2
  have bl := nonzero l hli 2 hl
  have bm := nonzero m hmi 6 hm
  intro x y
  constructor
  · intro h
    have ix := h i
    rw [eval,vzero,mul_zero,add_zero] at ix
    have ix0 : -C ≤ x := le_of_not_gt (fun e => by
      have he := mul_lt_mul_of_pos_right e ux; linarith [ix.1])
    have ix1 : x ≤ C := le_of_not_gt (fun e => by
      have he := mul_lt_mul_of_pos_right e ux; linarith [ix.2])
    have ix2 := h l
    rw [eval,uzero l hli,mul_zero,add_zero] at ix2
    rw [q2,eval,uzero l hli,mul_zero,add_zero] at hl
    have upper : y ≤ C := strip_bound_of_contact Cpos bl hl (by
      simpa only [sub_eq_add_neg,neg_mul] using (bounds l hli).2) ix2
    have ix6 := h m
    rw [eval,uzero m hmi,mul_zero,add_zero] at ix6
    rw [q6,eval,uzero m hmi,mul_zero,add_zero] at hm
    have lower : -C ≤ y := by
      have q : -y ≤ C := strip_bound_of_contact (B := -Q.b m) Cpos (neg_ne_zero.mpr bm)
        (by simpa [mul_neg,neg_mul] using hm)
        (by simpa [mul_neg,sub_neg_eq_add] using (bounds m hmi).1)
        (by simpa using ix6)
      linarith
    exact ⟨abs_le.mpr ⟨ix0,ix1⟩,abs_le.mpr ⟨lower,upper⟩⟩
  · rintro ⟨hx,hy⟩ l
    rw [abs_le] at hx hy
    rw [eval]
    rcases eq_or_ne l i with rfl | hl
    · rw [vzero,mul_zero,add_zero]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx.1 ux.le,
        mul_le_mul_of_nonneg_right hx.2 ux.le]
    · rw [uzero l hl,mul_zero,add_zero]
      have h := bounds l hl
      rcases le_or_gt 0 (Q.b l) with hb | hb
      · constructor <;> nlinarith [mul_le_mul_of_nonneg_right hy.1 hb,
          mul_le_mul_of_nonneg_right hy.2 hb,h.1.2,h.2.1]
      · constructor <;> nlinarith [mul_le_mul_of_nonpos_right hy.1 hb.le,
          mul_le_mul_of_nonpos_right hy.2 hb.le,h.1.1,h.2.2]

set_option maxHeartbeats 800000 in
/-- Every inscribed octagon either is centred and contacts every face, or its
plane cuts out a whole unit square. The square is described in an orthogonal
equal-length frame, with both affine parameters ranging from `-cos(π/8)` to
`cos(π/8)` and with physical side length one. -/
theorem octagon_whole_section_shape {P : RegPoly 8} (hP : Inscribed P) :
    (P.c = (1/2 : ℝ) • (1 : Pt) ∧ ∀ f : Face, ∃ j, OnFace f (P.vertex j)) ∨
      ∃ Q : RegPoly 8, Q.c=P.c ∧ Q.R=P.R ∧ Q.wholeSection=P.wholeSection ∧
        2*cos (π/8)*Q.R=1 ∧ ∀ x y, InCube (Q.planePoint x y) ↔
          |x| ≤ cos (π/8) ∧ |y| ≤ cos (π/8) := by
  obtain ⟨i,k,p0,p1,p4,_⟩ := oct_full_axis hP
  let T := P.shift k
  have hT : Inscribed T := RegPoly.shift_inscribed hP k
  have ht0 : T.vertex 0 i=1 := by rw [RegPoly.shift_vertex,zero_add]; exact p0
  have ht1 : T.vertex 1 i=1 := by rw [RegPoly.shift_vertex,add_comm]; exact p1
  have ht4 : T.vertex 4 i=0 := by rw [RegPoly.shift_vertex,add_comm]; exact p4
  obtain ⟨_,_,_,ht⟩ : T.c i=1/2 ∧ T.a i=1/2 ∧ T.b i=(√2-1)/2 ∧
      ((∀ j, j≠i → T.a j=T.b j*(1-√2)) ∨
        (T.c=(1/2 : ℝ) • (1 : Pt) ∧ ∀ f : Face, ∃ j, OnFace f (T.vertex j))) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact oct_section_frame hT 0 1 2 (fun _ _ => rfl) (by decide) ht0 ht1 ht4
    · exact oct_section_frame hT 1 0 2 (fun _ _ => by unfold dot; ring) (by decide) ht0 ht1 ht4
    · exact oct_section_frame hT 2 0 1 (fun _ _ => by unfold dot; ring) (by decide) ht0 ht1 ht4
  rcases ht with h | h
  · obtain ⟨len,box⟩ := oct_section_is_box_in_frame hT i ht0 ht1 ht4 h
    have shiftSection : T.wholeSection=P.wholeSection := rotated_wholeSection P (RegPoly.angle 8 k)
    exact Or.inr ⟨T.rotateFrame (π/8),rfl,rfl,(rotated_wholeSection T (π/8)).trans shiftSection,len,box⟩
  · refine Or.inl ⟨h.1,fun f => ?_⟩
    obtain ⟨j,hj⟩ := h.2 f
    rw [RegPoly.shift_vertex] at hj
    exact ⟨j+k,hj⟩

private def sectionReflection (c p : Pt) : Pt := (2 : ℝ) • c - p

private lemma sectionReflection_involutive (c : Pt) : Function.Involutive (sectionReflection c) := by
  intro p; funext i; simp [sectionReflection]

private lemma reflected_planePoint {n : ℕ} (P : RegPoly n) (x y : ℝ) :
    sectionReflection P.c (P.planePoint x y) = P.planePoint (-x) (-y) := by
  funext i; simp [sectionReflection,RegPoly.planePoint]; ring

private lemma oct_reflect_section {P : RegPoly 8} (hP : Inscribed P) {p : Pt}
    (hp : p ∈ P.wholeSection) : sectionReflection P.c p ∈ P.wholeSection := by
  rcases octagon_whole_section_shape hP with ⟨h,_⟩ | ⟨Q,hc,_,hs,_,box⟩
  · obtain ⟨hp,x,y,rfl⟩ := hp
    refine ⟨?_, -x, -y, reflected_planePoint P x y⟩
    intro i
    change 0 ≤ 2*P.c i-P.planePoint x y i ∧ 2*P.c i-P.planePoint x y i ≤ 1
    have hi := congrFun h i
    change P.c i = (1/2 : ℝ)*1 at hi
    exact ⟨by linarith [(hp i).2],by linarith [(hp i).1]⟩
  · rw [← hs] at hp ⊢
    obtain ⟨hp,x,y,rfl⟩ := hp
    rw [← hc,reflected_planePoint]
    exact ⟨(box _ _).mpr (by simpa only [abs_neg] using (box _ _).mp hp),-x,-y,rfl⟩

private lemma oct_reflect_extreme {P : RegPoly 8} (hP : Inscribed P) {p : Pt}
    (hp : p ∈ P.wholeSection.extremePoints ℝ) : sectionReflection P.c p ∈ P.wholeSection.extremePoints ℝ := by
  let r := sectionReflection P.c
  have inv := sectionReflection_involutive P.c
  refine ⟨oct_reflect_section hP hp.1,?_⟩
  intro a ha b hb hseg
  obtain ⟨x,y,x0,y0,hn,he⟩ := hseg
  have e : x • r a + y • r b = p := by
    funext i
    have h := congrFun he i
    change x*a i+y*b i=r p i at h
    simp only [r,sectionReflection,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
    linear_combination -h + 2*P.c i*hn
  have hh := hp.2 (oct_reflect_section hP ha) (oct_reflect_section hP hb) ⟨x,y,x0,y0,hn,e⟩
  change r a = p at hh
  exact (inv a).symm.trans (congrArg r hh)

private lemma oct_center_not_extreme {P : RegPoly 8} (hP : Inscribed P) :
    P.c ∉ P.wholeSection.extremePoints ℝ := by
  intro he
  have member (j : ℤ) : P.vertex j ∈ P.wholeSection :=
    ⟨inCube_vertex hP j,_,_,rfl⟩
  have a : P.vertex 0 = P.c + P.a := by simp [RegPoly.vertex,angle_zero]
  have b : P.vertex 4 = P.c - P.a := by
    rw [RegPoly.vertex,show RegPoly.angle 8 4 = π by norm_num [RegPoly.angle]; ring,cos_pi,sin_pi]
    simp [sub_eq_add_neg]
  have s : P.c ∈ openSegment ℝ (P.vertex 0) (P.vertex 4) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by rw [a,b]; funext i; simp; ring⟩
  have h := he.2 (member 0) (member 4) s
  rw [a] at h
  have zero : P.a=0 := add_left_cancel (h.trans (add_zero P.c).symm)
  have eq := P.a_sq
  simp [zero,dot] at eq
  nlinarith [sq_pos_of_pos P.R_pos]

private lemma no_involution_five : ¬ ∃ f : Fin 5 → Fin 5,
    (∀ i, f (f i) = i) ∧ ∀ i, f i ≠ i := by
  rintro ⟨f,inv,ne⟩
  let rep (i : Fin 5) := min i (f i)
  have rep_pair (i : Fin 5) : rep (f i)=rep i := by simp [rep,inv,min_comm]
  have choose_rep (i : Fin 5) : rep i=i ∨ rep i=f i := by
    rw [show rep i = min i (f i) from rfl]
    exact min_choice _ _
  let T := Finset.univ.image rep
  have fiber (t : Fin 5) (ht : t ∈ T) :
      ((Finset.univ : Finset (Fin 5)).filter (fun i => rep i=t)).card = 2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have rfix : rep (rep i)=rep i := by
      rcases choose_rep i with e | e
      · exact congrArg rep e
      · exact (congrArg rep e).trans (rep_pair i)
    have er : (Finset.univ.filter (fun x => rep x=rep i) : Finset (Fin 5)) = {rep i, f (rep i)} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro e
        rcases choose_rep x with h | h
        · exact Or.inl (h.symm.trans e)
        · exact Or.inr ((inv x).symm.trans (congrArg f (h.symm.trans e)))
      · rintro (rfl | rfl)
        · exact rfix
        · rw [rep_pair,rfix]
    rw [er]; simp [Ne.symm (ne (rep i))]
  have h := Finset.card_eq_sum_card_image rep Finset.univ
  change (Finset.univ : Finset (Fin 5)).card = ∑ t ∈ T, (Finset.univ.filter (fun i => rep i=t)).card at h
  rw [Finset.sum_congr rfl fiber] at h
  simp at h
  omega

/-- The entire section of an inscribed octagon never has exactly five corners.
Central reflection pairs its extreme points without fixed points. -/
theorem octagon_no_pentagonal_section {P : RegPoly 8} (hP : Inscribed P) :
    ¬ ∃ q : Fin 5 → Pt, Function.Injective q ∧ P.wholeSection.extremePoints ℝ = Set.range q := by
  classical
  rintro ⟨q,hq,he⟩
  let r := sectionReflection P.c
  have inv := sectionReflection_involutive P.c
  have mem (i : Fin 5) : q i ∈ P.wholeSection.extremePoints ℝ := he.symm ▸ Set.mem_range_self i
  have cover (i : Fin 5) : ∃ j, q j = r (q i) := by
    have h := oct_reflect_extreme hP (mem i)
    rw [he] at h
    exact h
  choose f hf using cover
  apply no_involution_five
  refine ⟨f,fun i => hq ((hf (f i)).trans ((congrArg r (hf i)).trans (inv (q i)))),?_⟩
  intro i e
  have h := hf i
  rw [e] at h
  have hc : q i=P.c := by
    funext k; have hh := congrFun h k
    change q i k = 2*P.c k-q i k at hh
    linarith
  exact oct_center_not_extreme hP (hc ▸ mem i)

end NgonsOnCube
