import NgonsOnCube.Heptagon6
import NgonsOnCube.OctagonClass

/-!
# The heptagon classification: infrastructure (appendix `app:heptagons`)

* `hept_paper`: every regular heptagon, written on the paper's unit heptagon
  `pⱼ = (uⱼ, vⱼ) = (sin((2j−1)α), −cos((2j−1)α))`, has coordinates
  `xᵢ(pⱼ) = cᵢ + Aᵢ uⱼ + Bᵢ vⱼ` with `∑ Aᵢ² = ∑ Bᵢ² = R²` and `∑ Aᵢ Bᵢ = 0` (line 2944).
* `hept_same_face`, `hept_opp_face`: on one axis, two vertices on the same face are at most
  one step apart, and vertices on opposite faces are three or four steps apart (mod 7).
  This is Lemma `lem:odd` with indices.
* `hept_full_axis`: some axis holds an edge `{V_k, V_{k+1}}` on one face and `V_{k+4}` on the
  opposite one (Lemma `lem:odd`, part 2; line 398).
* `app_symmetry`: **Lemma `lem:app-symmetry`** (line 2948).
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Lemma `lem:app-symmetry` -/

/-- **Lemma `lem:app-symmetry`** (line 2948). -/
theorem app_symmetry {L M q d A B C D : ℝ} (hLM : |M| < L) (hM : M ≠ 0) (hd : 0 < d)
    (h1 : L * A + M * B = q) (h2 : L * C - M * D = q) (h3 : A * B + C * D = 0)
    (h4 : A ^ 2 + C ^ 2 = B ^ 2 + D ^ 2 + d ^ 2) : A = C ∧ B = -D := by
  have hL : 0 < L := lt_of_le_of_lt (abs_nonneg M) hLM
  have hA : A = (q - M * B) / L := by field_simp; linarith
  have hC : C = (q + M * D) / L := by field_simp; linarith
  have key : (B + D) * (q - M * (B - D)) = 0 := by
    rw [hA, hC] at h3; field_simp at h3; linear_combination h3
  rcases mul_eq_zero.1 key with h | h
  · refine ⟨?_, by linarith⟩
    rw [hA, hC, show B = -D by linarith]; ring_nf
  · exfalso
    have hq : q = M * (B - D) := by linarith
    have hA' : A = -(M * D) / L := by rw [hA, hq]; ring
    have hC' : C = M * B / L := by rw [hC, hq]; ring
    have hM2 : M ^ 2 < L ^ 2 := by
      have := sq_abs M; nlinarith [abs_nonneg M]
    have hsum : A ^ 2 + C ^ 2 = M ^ 2 / L ^ 2 * (B ^ 2 + D ^ 2) := by
      rw [hA', hC']; field_simp; ring
    have hlt : M ^ 2 / L ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hM2
    rcases (add_nonneg (sq_nonneg B) (sq_nonneg D)).eq_or_lt with h0 | h0
    · rw [← h0] at hsum; nlinarith
    · nlinarith

/-! ### The paper's frame -/

/-- Coefficient of `u = sin((2j−1)α)`. -/
def pA {n : ℕ} (Q : RegPoly n) (i : Fin 3) : ℝ := -(Q.a i * s7) + Q.b i * c7
/-- Coefficient of `v = −cos((2j−1)α)`. -/
def pB {n : ℕ} (Q : RegPoly n) (i : Fin 3) : ℝ := -(Q.a i * c7) - Q.b i * s7

lemma s7_c7_sq : s7 ^ 2 + c7 ^ 2 = 1 := by unfold s7 c7; exact sin_sq_add_cos_sq _

lemma hept_paper (Q : RegPoly 7) (j : ℤ) (i : Fin 3) :
    Q.vertex j i = Q.c i + pA Q i * sin ((2 * j - 1) * (π / 7))
      + pB Q i * (-cos ((2 * j - 1) * (π / 7))) := by
  rw [RegPoly.vertex_apply]
  have e : RegPoly.angle 7 j = (2 * j - 1) * (π / 7) + π / 7 := by
    unfold RegPoly.angle; push_cast; ring
  rw [e, cos_add, sin_add]
  unfold pA pB s7 c7
  ring

lemma hept_paper_frame (Q : RegPoly 7) :
    pA Q 0 ^ 2 + pA Q 1 ^ 2 + pA Q 2 ^ 2 = Q.R ^ 2 ∧
    pB Q 0 ^ 2 + pB Q 1 ^ 2 + pB Q 2 ^ 2 = Q.R ^ 2 ∧
    pA Q 0 * pB Q 0 + pA Q 1 * pB Q 1 + pA Q 2 * pB Q 2 = 0 := by
  have ha := Q.a_sq; have hb := Q.b_sq; have hab := Q.ab
  simp only [dot] at ha hb hab
  have h := s7_c7_sq
  unfold pA pB
  refine ⟨?_, ?_, ?_⟩
  · linear_combination s7 ^ 2 * ha + c7 ^ 2 * hb - 2 * s7 * c7 * hab + Q.R ^ 2 * h
  · linear_combination c7 ^ 2 * ha + s7 ^ 2 * hb + 2 * s7 * c7 * hab + Q.R ^ 2 * h
  · linear_combination s7 * c7 * ha - s7 * c7 * hb + (s7 ^ 2 - c7 ^ 2) * hab

/-- The unit heptagon values `(uⱼ, vⱼ)`, `j = 0, …, 6` (via `hu0`–`hu6`). -/
lemma hept_uv (Q : RegPoly 7) (i : Fin 3) :
    Q.vertex 0 i = Q.c i - pA Q i * s7 - pB Q i * c7 ∧
    Q.vertex 1 i = Q.c i + pA Q i * s7 - pB Q i * c7 ∧
    Q.vertex 2 i = Q.c i + pA Q i * sin (3 * π / 7) - pB Q i * cos (3 * π / 7) ∧
    Q.vertex 3 i = Q.c i + pA Q i * sin (2 * π / 7) + pB Q i * cos (2 * π / 7) ∧
    Q.vertex 4 i = Q.c i + pB Q i ∧
    Q.vertex 5 i = Q.c i - pA Q i * sin (2 * π / 7) + pB Q i * cos (2 * π / 7) ∧
    Q.vertex 6 i = Q.c i - pA Q i * sin (3 * π / 7) - pB Q i * cos (3 * π / 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hept_paper]
  · rw [hu0.1, hu0.2]; ring
  · rw [hu1.1, hu1.2]; ring
  · rw [hu2.1, hu2.2]; ring
  · rw [hu3.1, hu3.2]; ring
  · rw [hu4.1, hu4.2]; ring
  · rw [hu5.1, hu5.2]; ring
  · rw [hu6.1, hu6.2]; ring

/-! ### Contacts on one axis -/

/-- A constant coordinate cannot equal `0` or `1` (else every vertex is on one face). -/
lemma axis_ND {n : ℕ} {Q : RegPoly n} (hQ : Inscribed Q) (i : Fin 3) (ha : Q.a i = 0)
    (hb : Q.b i = 0) : Q.c i ≠ 0 ∧ Q.c i ≠ 1 := by
  have hconst : ∀ j, Q.vertex j i = Q.c i := by
    intro j; rw [RegPoly.vertex_apply, ha, hb]; ring
  constructor
  · intro hc; apply hQ.2
    exact ⟨⟨i, false⟩, fun j => ⟨inCube_vertex hQ j, by simp [Face.level, hconst, hc]⟩⟩
  · intro hc; apply hQ.2
    exact ⟨⟨i, true⟩, fun j => ⟨inCube_vertex hQ j, by simp [Face.level, hconst, hc]⟩⟩

lemma hept_axis_pos {Q : RegPoly 7} (hQ : Inscribed Q) (i : Fin 3) {j : ℤ}
    (hj : Lv (Q.vertex j i)) : 0 < Q.a i ^ 2 + Q.b i ^ 2 := by
  rcases (add_nonneg (sq_nonneg (Q.a i)) (sq_nonneg (Q.b i))).eq_or_lt with h | h
  · exfalso
    have ha : Q.a i = 0 := by nlinarith [sq_nonneg (Q.a i), sq_nonneg (Q.b i)]
    have hb : Q.b i = 0 := by nlinarith [sq_nonneg (Q.a i), sq_nonneg (Q.b i)]
    have hN := axis_ND hQ i ha hb
    rw [RegPoly.vertex_apply, ha, hb] at hj
    rcases hj with h | h
    · exact hN.1 (by linarith)
    · exact hN.2 (by linarith)
  · exact h

lemma hept_near {Q : RegPoly 7} (hQ : Inscribed Q) (i : Fin 3) {z : ℝ}
    (hM : 0 < Q.a i ^ 2 + Q.b i ^ 2)
    (hz : ∀ j : ℤ, Q.vertex j i = Q.c i + √(Q.a i ^ 2 + Q.b i ^ 2) * cos (2 * π * (j - z) / 7)) :
    (∀ j : ℤ, Q.vertex j i = 1 → ∃ q : ℤ, |(j : ℝ) - z - q * 7| ≤ 1 / 2) ∧
    (∀ j : ℤ, Q.vertex j i = 0 → ∃ q : ℤ, |(j : ℝ) - (z + 7 / 2) - q * 7| ≤ 1 / 2) := by
  have hn : (0 : ℕ) < 7 := by norm_num
  have hM' := Real.sqrt_pos.mpr hM
  have hz' : ∀ j : ℤ, Q.vertex j i
      = Q.c i + √(Q.a i ^ 2 + Q.b i ^ 2) * cos (2 * π * (j - z) / ((7 : ℕ) : ℝ)) := by
    intro j; rw [hz]; norm_num
  constructor
  · intro j hj
    have := near_of_max hn hM' hz' (j₀ := j)
      (fun k => by rw [hj]; exact ((inCube_vertex hQ k) i).2)
    simpa using this
  · intro j hj
    have := near_of_max (F := fun k => -Q.vertex k i) (c := -Q.c i) (z := z + 7 / 2) hn hM'
      (fun k => by
        rw [hz]
        have : 2 * π * ((k : ℝ) - (z + 7 / 2)) / ((7 : ℕ) : ℝ) = 2 * π * (k - z) / 7 - π := by
          push_cast; field_simp; ring
        rw [this, cos_sub_pi]; ring)
      (j₀ := j) (fun k => by simp only [hj, neg_zero, neg_nonpos]; exact ((inCube_vertex hQ k) i).1)
    simpa using this

lemma hept_sinusoid (Q : RegPoly 7) (i : Fin 3) : ∃ z : ℝ, ∀ j : ℤ,
    Q.vertex j i = Q.c i + √(Q.a i ^ 2 + Q.b i ^ 2) * cos (2 * π * (j - z) / 7) := by
  obtain ⟨z, hz⟩ := coord_sinusoid (by norm_num : (7 : ℕ) ≠ 0) Q i
  exact ⟨z, fun j => by rw [hz]; norm_num⟩

/-- Two vertices on the same face of an axis are at most one step apart (mod 7). -/
lemma hept_same_face {Q : RegPoly 7} (hQ : Inscribed Q) (i : Fin 3) {j j' : ℤ} {v : ℝ}
    (hv : v = 0 ∨ v = 1) (hj : Q.vertex j i = v) (hj' : Q.vertex j' i = v) :
    ∃ m : ℤ, -1 ≤ j - j' - 7 * m ∧ j - j' - 7 * m ≤ 1 := by
  have hM := hept_axis_pos hQ i (j := j) (by rw [hj]; exact hv)
  obtain ⟨z, hz⟩ := hept_sinusoid Q i
  obtain ⟨N1, N0⟩ := hept_near hQ i hM hz
  have key : ∀ w : ℝ, ∀ q q' : ℤ, |(j : ℝ) - w - q * 7| ≤ 1 / 2 → |(j' : ℝ) - w - q' * 7| ≤ 1 / 2 →
      ∃ m : ℤ, -1 ≤ j - j' - 7 * m ∧ j - j' - 7 * m ≤ 1 := by
    intro w q q' h1 h2
    rw [abs_le] at h1 h2
    refine ⟨q - q', ?_, ?_⟩
    · have : ((-1 : ℤ) : ℝ) ≤ ((j - j' - 7 * (q - q') : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((j - j' - 7 * (q - q') : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  rcases hv with rfl | rfl
  · obtain ⟨q, hq⟩ := N0 j hj; obtain ⟨q', hq'⟩ := N0 j' hj'; exact key _ q q' hq hq'
  · obtain ⟨q, hq⟩ := N1 j hj; obtain ⟨q', hq'⟩ := N1 j' hj'; exact key _ q q' hq hq'

/-- A vertex on the top face and one on the bottom face are three or four steps apart. -/
lemma hept_opp_face {Q : RegPoly 7} (hQ : Inscribed Q) (i : Fin 3) {t b : ℤ}
    (ht : Q.vertex t i = 1) (hb : Q.vertex b i = 0) :
    ∃ m : ℤ, 3 ≤ b - t - 7 * m ∧ b - t - 7 * m ≤ 4 := by
  have hM := hept_axis_pos hQ i (j := t) (by rw [ht]; exact Or.inr rfl)
  obtain ⟨z, hz⟩ := hept_sinusoid Q i
  obtain ⟨N1, N0⟩ := hept_near hQ i hM hz
  obtain ⟨q, hq⟩ := N1 t ht
  obtain ⟨q', hq'⟩ := N0 b hb
  rw [abs_le] at hq hq'
  refine ⟨q' - q, ?_, ?_⟩
  · have : ((2 : ℤ) : ℝ) < ((b - t - 7 * (q' - q) : ℤ) : ℝ) := by push_cast; linarith
    have : (2 : ℤ) < b - t - 7 * (q' - q) := by exact_mod_cast this
    omega
  · have : ((b - t - 7 * (q' - q) : ℤ) : ℝ) < ((5 : ℤ) : ℝ) := by push_cast; linarith
    have : b - t - 7 * (q' - q) < (5 : ℤ) := by exact_mod_cast this
    omega

lemma hept_cos_offsets :
    cos (2 * π * (-(1 / 2) : ℝ) / 7) = cos (π / 7) ∧ cos (2 * π * (1 / 2 : ℝ) / 7) = cos (π / 7) ∧
    cos (2 * π * (7 / 2 : ℝ) / 7) = -1 ∧ cos (2 * π * (3 : ℝ) / 7) = -cos (π / 7) ∧
    cos (2 * π * (4 : ℝ) / 7) = -cos (π / 7) ∧ cos (2 * π * (7 : ℝ) / 7) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 2 * π * (-(1 / 2) : ℝ) / 7 = -(π / 7) by ring, cos_neg]
  · ring_nf
  · rw [show 2 * π * (7 / 2 : ℝ) / 7 = π by ring, cos_pi]
  · rw [show 2 * π * (3 : ℝ) / 7 = π - π / 7 by ring, cos_pi_sub]
  · rw [show 2 * π * (4 : ℝ) / 7 = π / 7 + π by ring, cos_add_pi]
  · rw [show 2 * π * (7 : ℝ) / 7 = 2 * π by ring, cos_two_pi]

/-- **An edge and its opposite vertex on one axis** (Lemma `lem:odd`, part 2; line 398). -/
theorem hept_full_axis {P : RegPoly 7} (hP : Inscribed P) :
    ∃ i : Fin 3, ∃ k : ℤ, ∃ ℓ : ℝ, (ℓ = 0 ∨ ℓ = 1) ∧ P.vertex k i = ℓ ∧
      P.vertex (k + 1) i = ℓ ∧ P.vertex (k + 4) i = 1 - ℓ := by
  have hn : (0 : ℕ) < 7 := by norm_num
  have hodd : Odd 7 := ⟨3, rfl⟩
  have hsum := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at hsum
  have T := fun i => odd_pair_card_le_three hP hodd i
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (faceSet P i 0).card + (faceSet P i 1).card = 3 := by
    by_contra h; push Not at h
    have := T 0; have := T 1; have := T 2; have := h 0; have := h 1; have := h 2; omega
  have L := card_face_le_two hn hP i (Or.inl rfl)
  have U := card_face_le_two hn hP i (Or.inr rfl)
  have hM : 0 < P.a i ^ 2 + P.b i ^ 2 := coeffs_pos_of_card hP (Or.inr rfl) (by omega)
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  have c0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP hM hz hj)
  have c1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP hM hz hj)
  obtain ⟨j1, hj1⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 1).card)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by omega : 0 < (faceSet P i 0).card)
  obtain ⟨q1, hq1⟩ := near_of_mem_top hn hP hM hz hj1
  obtain ⟨q0, hq0⟩ := near_of_mem_bot hn hP hM hz hj0
  have v1 := (mem_faceSet.1 hj1).2
  have v0 := (mem_faceSet.1 hj0).2
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hept_cos_offsets
  rcases (by omega : 2 ≤ (faceSet P i 1).card ∨ 2 ≤ (faceSet P i 0).card) with h | h
  · -- an edge on the top face, the opposite vertex on the bottom
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.trans c1)
    have e1 := cos_of_near_half hn hk hq1
    have hw : z + ((7 : ℕ) : ℝ) / 2 = ((k + 4 : ℤ) : ℝ) := by push_cast; linarith
    have e0 := cos_of_near_int hn hw hq0
    rw [hz, e1] at v1
    rw [hz, cos_shift_half hn, e0] at v0
    simp only [Nat.cast_ofNat] at v1 v0 hz
    refine ⟨i, k, 1, Or.inr rfl, ?_, ?_, ?_⟩ <;> rw [hz, hk] <;> push_cast
    · rw [show (k : ℝ) - (k + 1 / 2) = -(1 / 2) by ring, o1]; linarith
    · rw [show (k : ℝ) + 1 - (k + 1 / 2) = 1 / 2 by ring, o2]; linarith
    · rw [show (k : ℝ) + 4 - (k + 1 / 2) = 7 / 2 by ring, o3]; linarith
  · -- an edge on the bottom face, the opposite vertex on the top
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h.trans c0)
    have hw : z + ((7 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := hk
    have e0 := cos_of_near_half hn hw hq0
    have hz3 : z = ((k - 3 : ℤ) : ℝ) := by push_cast at hk ⊢; linarith
    have e1 := cos_of_near_int hn hz3 hq1
    rw [hz, e1] at v1
    rw [hz, cos_shift_half hn, e0] at v0
    simp only [Nat.cast_ofNat] at v1 v0 hz hz3
    refine ⟨i, k, 0, Or.inl rfl, ?_, ?_, ?_⟩ <;> rw [hz, hz3] <;> push_cast
    · rw [show (k : ℝ) - (k - 3) = 3 by ring, o4]; linarith
    · rw [show (k : ℝ) + 1 - (k - 3) = 4 by ring, o5]; linarith
    · rw [show (k : ℝ) + 4 - (k - 3) = 7 by ring, o6]; linarith

/-! ### Trigonometric identities at `3π/7` -/

lemma hC3_sq : cos (3 * π / 7) ^ 2 = (1 - c7) / 2 := by
  have h : cos (6 * π / 7) = -c7 := by
    unfold c7; rw [show 6 * π / 7 = π - π / 7 by ring, cos_pi_sub]
  rw [show 6 * π / 7 = 2 * (3 * π / 7) by ring, cos_two_mul] at h
  linarith

lemma hS3_sq : sin (3 * π / 7) ^ 2 = (1 + c7) / 2 := by
  have := sin_sq_add_cos_sq (3 * π / 7); rw [hC3_sq] at this; linarith

lemma hS3C3 : 2 * sin (3 * π / 7) * cos (3 * π / 7) = s7 := by
  rw [← sin_two_mul, show 2 * (3 * π / 7) = π - π / 7 by ring, sin_pi_sub]; rfl

lemma hedge : sin (3 * π / 7) * (sin (3 * π / 7) - sin (2 * π / 7))
    = cos (3 * π / 7) * (cos (2 * π / 7) + cos (3 * π / 7)) := by
  have h1 : cos (3 * π / 7) * cos (2 * π / 7) + sin (3 * π / 7) * sin (2 * π / 7) = c7 := by
    rw [← cos_sub, show 3 * π / 7 - 2 * π / 7 = π / 7 by ring]; rfl
  have h2 := hS3_sq; have h3 := hC3_sq
  linear_combination -h1 + h2 - h3

/-! ### The three cases (lines 2994–3132) -/

/-- **Case I**: edges `{V₂,V₃}` on `W` and `{V₅,V₆}` on `V` give `2c R² = d²(1+c)`. -/
lemma caseI_alg {AW BW AV BV : ℝ} (hW : AW * cos (3 * π / 7) = BW * sin (3 * π / 7))
    (hV : -(AV * cos (3 * π / 7)) = BV * sin (3 * π / 7))
    (F1 : AW ^ 2 + AV ^ 2 = BW ^ 2 + BV ^ 2 + hd ^ 2) :
    2 * c7 * (AW ^ 2 + AV ^ 2) = hd ^ 2 * (1 + c7) := by
  have q1 : BW ^ 2 * sin (3 * π / 7) ^ 2 = AW ^ 2 * cos (3 * π / 7) ^ 2 := by
    rw [← mul_pow, ← mul_pow, hW]
  have q2 : BV ^ 2 * sin (3 * π / 7) ^ 2 = AV ^ 2 * cos (3 * π / 7) ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← hV]; ring
  linear_combination 2 * sin (3 * π / 7) ^ 2 * F1 + 2 * q1 + 2 * q2
    + (2 * hd ^ 2 - 2 * (AW ^ 2 + AV ^ 2)) * hS3_sq + 2 * (AW ^ 2 + AV ^ 2) * hC3_sq

/-- **Case II**: a full triple (edge plus opposite vertex) on `W` gives `R² = d²(1 + cos 3α)`. -/
lemma caseII_alg {AW BW AV BV : ℝ}
    (hW : AW * cos (3 * π / 7) = BW * sin (3 * π / 7) ∨
      -(AW * cos (3 * π / 7)) = BW * sin (3 * π / 7))
    (hA : 4 * AW ^ 2 * sin (3 * π / 7) ^ 2 = 1)
    (F1 : AW ^ 2 + AV ^ 2 = BW ^ 2 + BV ^ 2 + hd ^ 2) (F2 : AW * BW + AV * BV = 0) :
    AW ^ 2 + AV ^ 2 = hd ^ 2 * (1 + cos (3 * π / 7)) := by
  have hS := hS3_sq; have hC := hC3_sq; have hSC := hS3C3; have hdm := hd_mul
  have hs7 := s7_sq
  have hC3p : 0 < cos (3 * π / 7) := b7_pos
  have hS3p : 0 < sin (3 * π / 7) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have q1 : BW ^ 2 * sin (3 * π / 7) ^ 2 = AW ^ 2 * cos (3 * π / 7) ^ 2 := by
    rcases hW with h | h
    · rw [← mul_pow, ← mul_pow, h]
    · rw [← mul_pow, ← mul_pow, ← h]; ring
  have hd2 : hd ^ 2 * (1 + c7) ^ 2 = 1 := by rw [← mul_pow, hdm]; ring
  have hAW : AW ^ 2 = hd ^ 2 * sin (3 * π / 7) ^ 2 := by
    rw [hS] at hA ⊢
    have h2 : AW ^ 2 * (2 * (1 + c7)) = 1 := by linarith
    have h3 : hd ^ 2 * ((1 + c7) / 2) * (2 * (1 + c7)) = 1 := by linear_combination hd2
    have hp : (0 : ℝ) < 2 * (1 + c7) := by linarith [c7_pos]
    exact mul_right_cancel₀ hp.ne' (h2.trans h3.symm)
  have hBW : BW ^ 2 = hd ^ 2 * cos (3 * π / 7) ^ 2 := by
    have h : BW ^ 2 * sin (3 * π / 7) ^ 2
        = hd ^ 2 * cos (3 * π / 7) ^ 2 * sin (3 * π / 7) ^ 2 := by
      rw [q1, hAW]; ring
    exact mul_right_cancel₀ (pow_pos hS3p 2).ne' h
  have hABW : (AW * BW) ^ 2 = hd ^ 4 * s7 ^ 2 / 4 := by
    rw [mul_pow, hAW, hBW, ← hSC]; ring
  have hdiff : AV ^ 2 - BV ^ 2 = hd ^ 2 * (1 - c7) := by
    have h := F1; rw [hAW, hBW, hS, hC] at h; linarith
  have hprod : (AV * BV) ^ 2 = hd ^ 4 * s7 ^ 2 / 4 := by
    rw [show AV * BV = -(AW * BW) by linarith, neg_sq, hABW]
  have hsq : (AV ^ 2 + BV ^ 2) ^ 2 = (2 * hd ^ 2 * cos (3 * π / 7)) ^ 2 := by
    have e : (AV ^ 2 + BV ^ 2) ^ 2 = (AV ^ 2 - BV ^ 2) ^ 2 + 4 * (AV * BV) ^ 2 := by ring
    rw [e, hdiff, hprod, mul_pow, mul_pow, hC, hs7]; ring
  have hVsum : AV ^ 2 + BV ^ 2 = 2 * hd ^ 2 * cos (3 * π / 7) :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have h := F1; rw [hAW, hBW] at h
  have hsc := sin_sq_add_cos_sq (3 * π / 7)
  nlinarith

/-- **Case III**: single vertices `V₂ | V₅` on `W` and `V₃ | V₆` on `V`. With the paper's
normalisation `(A_W, B_W) = (H, −v)`, Lemma `lem:app-symmetry` gives a symmetric solution, `H`
solves the quadratic, and the supporting-line inequalities select the root `b` of the theorem. -/
lemma caseIII_alg {H v C D : ℝ}
    (e1 : (sin (2 * π / 7) + sin (3 * π / 7)) * H + (cos (2 * π / 7) + cos (3 * π / 7)) * v = 1)
    (e2 : (sin (2 * π / 7) + sin (3 * π / 7)) * C + (cos (2 * π / 7) + cos (3 * π / 7)) * D = 1)
    (F2 : H * (-v) + C * D = 0) (F1 : H ^ 2 + C ^ 2 = v ^ 2 + D ^ 2 + hd ^ 2)
    (i4 : 0 ≤ H * sin (2 * π / 7) - v * (1 - cos (2 * π / 7)))
    (i6 : 0 ≤ H * (sin (2 * π / 7) - sin (3 * π / 7))
      + v * (cos (2 * π / 7) + cos (3 * π / 7))) :
    H ^ 2 + C ^ 2 = 2 * heptRoot ^ 2 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := trig7_bounds
  rw [hS_eq, hT_eq] at e1 e2
  rw [hT_eq] at i6
  obtain ⟨c1, c2⟩ := c7_bounds; obtain ⟨k1, k2⟩ := k14_bounds; obtain ⟨s1, s2⟩ := s7_bounds
  have hSpos : 0 < 2 * c7 * k14 := by positivity
  have hTpos : 0 < 2 * s7 * k14 := by have := s7_pos; have := k14_pos; positivity
  have hck := ck_bounds; have hsk := sk_bounds
  have hlt : |-(2 * s7 * k14)| < 2 * c7 * k14 := by
    rw [abs_neg, abs_of_pos hTpos]; linarith
  obtain ⟨hHC, hvD⟩ := app_symmetry (L := 2 * c7 * k14) (M := -(2 * s7 * k14)) (q := 1)
    (A := H) (B := -v) (C := C) (D := D) hlt (by linarith) hd_pos
    (by linear_combination e1) (by linear_combination e2) (by linear_combination F2)
    (by linear_combination F1)
  have hDv : D = v := by linarith
  have HW : H ^ 2 - v ^ 2 = hd ^ 2 / 2 := by rw [← hHC, hDv] at F1; linarith
  have hH : 0 < H := by
    by_contra h; push Not at h
    have hv0 : v ≤ 0 := by nlinarith
    nlinarith
  have hv : 0 < v := by nlinarith
  have hwT : v * (2 * s7 * k14) = 1 - 2 * c7 * k14 * H := by linarith
  have hq : (1 + c7) * (2 * c7 ^ 2 - 1) * H ^ 2 - 2 * c7 * k14 * H + (2 - c7) / 2 = 0 := by
    linear_combination (-1 / 2) * ((2 * s7 * k14) ^ 2 * HW
      - (2 * H * c7 * k14 - 2 * k14 * s7 * v - 1) * hwT
      - (2 * k14 ^ 2 * (2 * H ^ 2 - hd ^ 2)) * s7_sq
      + (2 * (4 * H ^ 2 * c7 ^ 2 - 2 * H ^ 2 - c7 ^ 2 * hd ^ 2 + hd ^ 2)) * k14_sq
      - ((c7 - 1) * (c7 * hd + hd + 1)) * hd_mul)
  have hA := hA7_pos
  rw [cos2_7] at hA
  have hsq : √hD ^ 2 = c7 ^ 2 * k14 ^ 2 - 1 / 2 * (1 + c7) * (2 * c7 ^ 2 - 1) * (2 - c7) := by
    rw [Real.sq_sqrt (by linarith [hD_bounds.1])]; unfold hD; rw [cos2_7]
  have hroot : heptRoot * ((1 + c7) * (2 * c7 ^ 2 - 1)) = c7 * k14 - √hD := by
    rw [heptRoot_eq, cos2_7, div_mul_cancel₀ _ hA.ne']
  set A7 := (1 + c7) * (2 * c7 ^ 2 - 1) with hA7
  set Hp := (c7 * k14 + √hD) / A7 with hHp
  have hrootp : Hp * A7 = c7 * k14 + √hD := by rw [hHp, div_mul_cancel₀ _ hA.ne']
  have hfac : A7 * (A7 * ((H - heptRoot) * (H - Hp))) = 0 := by
    have e : A7 * (A7 * ((H - heptRoot) * (H - Hp)))
        = A7 * (A7 * H ^ 2) - A7 * H * (heptRoot * A7 + Hp * A7) + (heptRoot * A7) * (Hp * A7) := by
      ring
    rw [e, hroot, hrootp]
    linear_combination A7 * hq - hsq
  have hne : H ≠ Hp := by
    intro hE
    have hb := sqrt_hD_bounds
    have hAb := hA7_bounds; rw [cos2_7] at hAb
    have hHp1 : 0.74 < Hp := by
      rw [hHp, lt_div_iff₀ hA]; linarith [hck.1]
    have hp1 : (1.7564 : ℝ) * 0.74 < (2 * c7 * k14) * Hp :=
      mul_lt_mul'' (by linarith [hck.1]) hHp1 (by norm_num) (by norm_num)
    have hTv : 0 < (2 * s7 * k14) * v := mul_pos hTpos hv
    rw [← hE] at hp1
    linarith
  have h0 := (mul_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hA.ne')).resolve_left hA.ne'
  have hH0 : H = heptRoot := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd (by linarith) hne
  rw [← hHC, hH0]; ring

/-! ### From `R` to the side -/

lemma hept_side_I {Q : RegPoly 7} (h : 2 * c7 * Q.R ^ 2 = hd ^ 2 * (1 + c7)) :
    Q.side = sHept4 := by
  have hR := Q.R_pos
  have hc := c7_pos; have hc1 := c7_lt_one
  have hdm := hd_mul
  have hd2 : hd ^ 2 * (1 + c7) ^ 2 = 1 := by rw [← mul_pow, hdm]; ring
  have hside : Q.side = 2 * Q.R * s7 := by
    unfold RegPoly.side s7; rw [show ((7 : ℕ) : ℝ) = 7 by norm_num]
  have key : c7 * (4 * Q.R ^ 2 * s7 ^ 2) = 2 - 2 * c7 := by
    linear_combination 2 * s7 ^ 2 * h + 2 * hd ^ 2 * (1 + c7) * s7_sq + 2 * (1 - c7) * hd2
  have h2c : 2 / c7 = 4 * Q.R ^ 2 * s7 ^ 2 + 2 := by
    rw [div_eq_iff hc.ne']; linarith
  have hq : 0 ≤ 2 / c7 - 2 := by
    rw [h2c]; have : 0 ≤ 4 * Q.R ^ 2 * s7 ^ 2 := by positivity
    linarith
  have hpos : 0 ≤ Q.side := by rw [hside]; have := s7_pos; positivity
  unfold sHept4
  refine (pow_left_inj₀ hpos (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [show 2 / cos (π / 7) - 2 = 2 / c7 - 2 by rfl, Real.sq_sqrt hq, hside, h2c]; ring

lemma hept_side_II {Q : RegPoly 7} (h : Q.R ^ 2 = hd ^ 2 * (1 + cos (3 * π / 7))) :
    Q.side = sHept5 := by
  have hR := Q.R_pos
  have hb := b7_pos
  have hRe : Q.R = hd * √(1 + cos (3 * π / 7)) := by
    have hpos : 0 ≤ hd * √(1 + cos (3 * π / 7)) := by have := hd_pos; positivity
    refine (pow_left_inj₀ hR.le hpos two_ne_zero).1 ?_
    rw [h, mul_pow, Real.sq_sqrt (by unfold b7 at hb; linarith)]
  unfold RegPoly.side sHept5
  rw [hRe, show ((7 : ℕ) : ℝ) = 7 by norm_num]
  unfold hd c7
  have : 0 < 1 + cos (π / 7) := by have := c7_pos; unfold c7 at this; linarith
  field_simp

lemma hept_side_III {Q : RegPoly 7} (h : Q.R ^ 2 = 2 * heptRoot ^ 2) : Q.side = sHept6 := by
  have hR := Q.R_pos
  have hH := heptRoot_bounds.1
  have hRe : Q.R = √2 * heptRoot := by
    have hpos : 0 ≤ √2 * heptRoot := by positivity
    refine (pow_left_inj₀ hR.le hpos two_ne_zero).1 ?_
    rw [h, mul_pow, sqrt2_sq]
  unfold RegPoly.side sHept6
  rw [hRe, show ((7 : ℕ) : ℝ) = 7 by norm_num]; ring

/-! ### Pairs of contacts on one axis -/

/-- Two contacts on one axis: same face (at most one step apart) or opposite faces
(three or four steps apart). -/
lemma hept_pair {Q : RegPoly 7} (hQ : Inscribed Q) (W : Fin 3) {j j' : ℤ}
    (hj : Lv (Q.vertex j W)) (hj' : Lv (Q.vertex j' W)) :
    (Q.vertex j W = Q.vertex j' W ∧ ∃ m : ℤ, -1 ≤ j - j' - 7 * m ∧ j - j' - 7 * m ≤ 1) ∨
    (Q.vertex j W = 1 ∧ Q.vertex j' W = 0 ∧ ∃ m : ℤ, 3 ≤ j' - j - 7 * m ∧ j' - j - 7 * m ≤ 4) ∨
    (Q.vertex j W = 0 ∧ Q.vertex j' W = 1 ∧ ∃ m : ℤ, 3 ≤ j - j' - 7 * m ∧ j - j' - 7 * m ≤ 4) := by
  rcases hj with h | h <;> rcases hj' with h' | h'
  · exact Or.inl ⟨by rw [h, h'], hept_same_face hQ W (Or.inl rfl) h h'⟩
  · exact Or.inr (Or.inr ⟨h, h', hept_opp_face hQ W h' h⟩)
  · exact Or.inr (Or.inl ⟨h, h', hept_opp_face hQ W h h'⟩)
  · exact Or.inl ⟨by rw [h, h'], hept_same_face hQ W (Or.inr rfl) h h'⟩

/-! ### Assembly -/

/-- The paper-frame relations behind cases I–III, for the two free axes `W`, `V`. -/
lemma hept_case_analysis {Q : RegPoly 7} (hQ : Inscribed Q) (W V : Fin 3)
    (F1 : pA Q W ^ 2 + pA Q V ^ 2 = pB Q W ^ 2 + pB Q V ^ 2 + hd ^ 2)
    (F2 : pA Q W * pB Q W + pA Q V * pB Q V = 0)
    (c2 : Lv (Q.vertex 2 W) ∨ Lv (Q.vertex 2 V)) (c3 : Lv (Q.vertex 3 W) ∨ Lv (Q.vertex 3 V))
    (c5 : Lv (Q.vertex 5 W) ∨ Lv (Q.vertex 5 V)) (c6 : Lv (Q.vertex 6 W) ∨ Lv (Q.vertex 6 V)) :
    2 * c7 * (pA Q W ^ 2 + pA Q V ^ 2) = hd ^ 2 * (1 + c7) ∨
    pA Q W ^ 2 + pA Q V ^ 2 = hd ^ 2 * (1 + cos (3 * π / 7)) ∨
    pA Q W ^ 2 + pA Q V ^ 2 = 2 * heptRoot ^ 2 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := trig7_bounds
  have hTpos : 0 < cos (2 * π / 7) + cos (3 * π / 7) := by linarith
  have hS3p : 0 < sin (3 * π / 7) := by linarith
  have hed := hedge
  -- symmetric forms
  have F1' : pA Q V ^ 2 + pA Q W ^ 2 = pB Q V ^ 2 + pB Q W ^ 2 + hd ^ 2 := by linarith
  have F2' : pA Q V * pB Q V + pA Q W * pB Q W = 0 := by linarith
  have sw : ∀ t : ℝ, pA Q V ^ 2 + pA Q W ^ 2 = t → pA Q W ^ 2 + pA Q V ^ 2 = t :=
    fun t h => by linarith
  -- edge relations from equal values
  have edge23 : ∀ U : Fin 3, Q.vertex 2 U = Q.vertex 3 U →
      pA Q U * cos (3 * π / 7) = pB Q U * sin (3 * π / 7) := by
    intro U h
    obtain ⟨-, -, u2, u3, -⟩ := hept_uv Q U
    rw [u2, u3] at h
    have h1 : pA Q U * (sin (3 * π / 7) - sin (2 * π / 7))
        = pB Q U * (cos (2 * π / 7) + cos (3 * π / 7)) := by linarith
    have h2 : (pA Q U * cos (3 * π / 7) - pB Q U * sin (3 * π / 7))
        * (cos (2 * π / 7) + cos (3 * π / 7)) = 0 := by
      linear_combination sin (3 * π / 7) * h1 - pA Q U * hed
    have := (mul_eq_zero.1 h2).resolve_right hTpos.ne'
    linarith
  have edge56 : ∀ U : Fin 3, Q.vertex 5 U = Q.vertex 6 U →
      -(pA Q U * cos (3 * π / 7)) = pB Q U * sin (3 * π / 7) := by
    intro U h
    obtain ⟨-, -, -, -, -, u5, u6⟩ := hept_uv Q U
    rw [u5, u6] at h
    have h1 : pA Q U * (sin (3 * π / 7) - sin (2 * π / 7))
        = -(pB Q U * (cos (2 * π / 7) + cos (3 * π / 7))) := by linarith
    have h2 : (pA Q U * cos (3 * π / 7) + pB Q U * sin (3 * π / 7))
        * (cos (2 * π / 7) + cos (3 * π / 7)) = 0 := by
      linear_combination sin (3 * π / 7) * h1 - pA Q U * hed
    have := (mul_eq_zero.1 h2).resolve_right hTpos.ne'
    linarith
  -- a full triple fixes |A|
  have full26 : ∀ U : Fin 3, (Q.vertex 2 U = 1 ∧ Q.vertex 6 U = 0) ∨
      (Q.vertex 2 U = 0 ∧ Q.vertex 6 U = 1) → 4 * pA Q U ^ 2 * sin (3 * π / 7) ^ 2 = 1 := by
    intro U h
    obtain ⟨-, -, u2, -, -, -, u6⟩ := hept_uv Q U
    have hd2 : 2 * pA Q U * sin (3 * π / 7) = 1 ∨ 2 * pA Q U * sin (3 * π / 7) = -1 := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · left; rw [u2] at a; rw [u6] at b; linarith
      · right; rw [u2] at a; rw [u6] at b; linarith
    rcases hd2 with h | h <;> nlinarith
  -- Case A: one axis holds V₂ and V₃
  have caseA : ∀ U U' : Fin 3,
      (pA Q U ^ 2 + pA Q U' ^ 2 = pB Q U ^ 2 + pB Q U' ^ 2 + hd ^ 2) →
      (pA Q U * pB Q U + pA Q U' * pB Q U' = 0) →
      Lv (Q.vertex 2 U) → Lv (Q.vertex 3 U) →
      (Lv (Q.vertex 5 U) ∨ Lv (Q.vertex 5 U')) → (Lv (Q.vertex 6 U) ∨ Lv (Q.vertex 6 U')) →
      2 * c7 * (pA Q U ^ 2 + pA Q U' ^ 2) = hd ^ 2 * (1 + c7) ∨
      pA Q U ^ 2 + pA Q U' ^ 2 = hd ^ 2 * (1 + cos (3 * π / 7)) := by
    intro U U' G1 G2 h2 h3 d5 d6
    have e23 : Q.vertex 2 U = Q.vertex 3 U := by
      rcases hept_pair hQ U h2 h3 with ⟨e, -⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩
      · exact e
      · omega
      · omega
    have hU := edge23 U e23
    by_cases h6 : Lv (Q.vertex 6 U)
    · -- full triple {2,3} | {6}
      right
      refine caseII_alg (Or.inl hU) (full26 U ?_) G1 G2
      rcases hept_pair hQ U h2 h6 with ⟨-, m, hm⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
      · omega
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨a, b⟩
    · left
      have h6' := d6.resolve_left h6
      have h5' : Lv (Q.vertex 5 U') := by
        refine d5.resolve_left (fun h5 => ?_)
        rcases hept_pair hQ U h2 h5 with ⟨-, m, hm⟩ | ⟨a, b, m, hm⟩ | ⟨a, b, m, hm⟩
        · omega
        · rcases hept_pair hQ U h3 h5 with ⟨-, m', hm'⟩ | ⟨-, -, m', hm'⟩ | ⟨-, -, m', hm'⟩ <;>
            omega
        · rcases hept_pair hQ U h3 h5 with ⟨-, m', hm'⟩ | ⟨-, -, m', hm'⟩ | ⟨-, -, m', hm'⟩ <;>
            omega
      have e56 : Q.vertex 5 U' = Q.vertex 6 U' := by
        rcases hept_pair hQ U' h5' h6' with ⟨e, -⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩
        · exact e
        · omega
        · omega
      exact caseI_alg hU (edge56 U' e56) G1
  by_cases A : (Lv (Q.vertex 2 W) ∧ Lv (Q.vertex 3 W)) ∨ (Lv (Q.vertex 2 V) ∧ Lv (Q.vertex 3 V))
  · rcases A with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rcases caseA W V F1 F2 h2 h3 c5 c6 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases caseA V W F1' F2' h2 h3 c5.symm c6.symm with h | h
      · left; linarith
      · exact Or.inr (Or.inl (sw _ h))
  push Not at A
  -- Case B: one axis holds V₅ and V₆ (and then also V₂, else Case A)
  have caseB : ∀ U U' : Fin 3,
      (pA Q U ^ 2 + pA Q U' ^ 2 = pB Q U ^ 2 + pB Q U' ^ 2 + hd ^ 2) →
      (pA Q U * pB Q U + pA Q U' * pB Q U' = 0) →
      Lv (Q.vertex 5 U) → Lv (Q.vertex 6 U) →
      (Lv (Q.vertex 2 U) ∨ Lv (Q.vertex 2 U')) → (Lv (Q.vertex 3 U) ∨ Lv (Q.vertex 3 U')) →
      ¬ (Lv (Q.vertex 2 U') ∧ Lv (Q.vertex 3 U')) →
      pA Q U ^ 2 + pA Q U' ^ 2 = hd ^ 2 * (1 + cos (3 * π / 7)) := by
    intro U U' G1 G2 h5 h6 d2 d3 nA
    have e56 : Q.vertex 5 U = Q.vertex 6 U := by
      rcases hept_pair hQ U h5 h6 with ⟨e, -⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩
      · exact e
      · omega
      · omega
    have hU := edge56 U e56
    have h3U : ¬ Lv (Q.vertex 3 U) := by
      intro h3
      rcases hept_pair hQ U h3 h5 with ⟨-, m, hm⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩ <;> omega
    have h3' := d3.resolve_left h3U
    have h2U : Lv (Q.vertex 2 U) := by
      by_contra h2U
      exact nA ⟨d2.resolve_left h2U, h3'⟩
    refine caseII_alg (Or.inr hU) (full26 U ?_) G1 G2
    rcases hept_pair hQ U h2U h6 with ⟨-, m, hm⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
    · omega
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
  by_cases B : (Lv (Q.vertex 5 W) ∧ Lv (Q.vertex 6 W)) ∨ (Lv (Q.vertex 5 V) ∧ Lv (Q.vertex 6 V))
  · rcases B with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Or.inr (Or.inl (caseB W V F1 F2 h5 h6 c2 c3 (fun h => A.2 h.1 h.2)))
    · exact Or.inr (Or.inl (sw _ (caseB V W F1' F2' h5 h6 c2.symm c3.symm
        (fun h => A.1 h.1 h.2))))
  push Not at B
  -- Case C: V₂ | V₅ on one axis, V₃ | V₆ on the other
  have caseC : ∀ U U' : Fin 3,
      (pA Q U ^ 2 + pA Q U' ^ 2 = pB Q U ^ 2 + pB Q U' ^ 2 + hd ^ 2) →
      (pA Q U * pB Q U + pA Q U' * pB Q U' = 0) →
      Lv (Q.vertex 2 U) → Lv (Q.vertex 5 U) → Lv (Q.vertex 3 U') → Lv (Q.vertex 6 U') →
      pA Q U ^ 2 + pA Q U' ^ 2 = 2 * heptRoot ^ 2 := by
    intro U U' G1 G2 h2 h5 h3 h6
    obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := hept_uv Q U
    obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := hept_uv Q U'
    have b4 := (inCube_vertex hQ 4) U
    have b6 := (inCube_vertex hQ 6) U
    -- σ = x(2) − x(5) and τ = x(3) − x(6) are ±1
    obtain ⟨σ, hσ, hx25, hσ4, hσ6⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ Q.vertex 2 U - Q.vertex 5 U = σ ∧
        0 ≤ σ * (Q.vertex 4 U - Q.vertex 5 U) ∧ 0 ≤ σ * (Q.vertex 6 U - Q.vertex 5 U) := by
      rcases hept_pair hQ U h2 h5 with ⟨-, m, hm⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
      · omega
      · exact ⟨1, by norm_num, by rw [a, b]; norm_num, by rw [b]; linarith [b4.1],
          by rw [b]; linarith [b6.1]⟩
      · exact ⟨-1, by norm_num, by rw [a, b]; norm_num, by rw [b]; linarith [b4.2],
          by rw [b]; linarith [b6.2]⟩
    obtain ⟨τ, hτ, hy36⟩ : ∃ τ : ℝ, τ ^ 2 = 1 ∧ Q.vertex 3 U' - Q.vertex 6 U' = τ := by
      rcases hept_pair hQ U' h3 h6 with ⟨-, m, hm⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
      · omega
      · exact ⟨1, by norm_num, by rw [a, b]; norm_num⟩
      · exact ⟨-1, by norm_num, by rw [a, b]; norm_num⟩
    rw [x2, x5] at hx25
    rw [x4, x5] at hσ4
    rw [x6, x5] at hσ6
    rw [y3, y6] at hy36
    have key := caseIII_alg (H := σ * pA Q U) (v := -(σ * pB Q U)) (C := τ * pA Q U')
      (D := τ * pB Q U')
      (by linear_combination σ * hx25 + hσ)
      (by linear_combination τ * hy36 + hτ)
      (by linear_combination hσ * 0 + (pA Q U * pB Q U) * hσ + (pA Q U' * pB Q U') * hτ + G2)
      (by linear_combination (pA Q U ^ 2 - pB Q U ^ 2) * hσ
        + (pA Q U' ^ 2 - pB Q U' ^ 2) * hτ + G1)
      (by linear_combination hσ4) (by linear_combination hσ6)
    linear_combination key - pA Q U ^ 2 * hσ - pA Q U' ^ 2 * hτ
  right; right
  -- V₂ is on some axis; V₃ then on the other one
  rcases c2 with h2 | h2
  · have h3 : Lv (Q.vertex 3 V) := c3.resolve_left (A.1 h2)
    have h5 : Lv (Q.vertex 5 W) := by
      refine c5.resolve_right (fun h5 => ?_)
      rcases hept_pair hQ V h3 h5 with ⟨-, m, hm⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩ <;> omega
    have h6 : Lv (Q.vertex 6 V) := c6.resolve_left (B.1 h5)
    exact caseC W V F1 F2 h2 h5 h3 h6
  · have h3 : Lv (Q.vertex 3 W) := c3.resolve_right (A.2 h2)
    have h5 : Lv (Q.vertex 5 V) := by
      refine c5.resolve_left (fun h5 => ?_)
      rcases hept_pair hQ W h3 h5 with ⟨-, m, hm⟩ | ⟨-, -, m, hm⟩ | ⟨-, -, m, hm⟩ <;> omega
    have h6 : Lv (Q.vertex 6 W) := c6.resolve_right (B.2 h5)
    exact sw _ (caseC V W F1' F2' h2 h5 h3 h6)

/-- Every vertex lies on a face. -/
lemma vertex_cover {n : ℕ} {Q : RegPoly n} (hQ : Inscribed Q) (j : ℤ) :
    ∃ i : Fin 3, Lv (Q.vertex j i) := by
  obtain ⟨f, -, hf⟩ := hQ.1 j
  refine ⟨f.axis, ?_⟩
  unfold Face.level at hf
  split at hf
  · exact Or.inr hf
  · exact Or.inl hf

set_option maxHeartbeats 1000000 in
/-- Reduction to `hept_case_analysis` for a labelling `i0, X, Y` of the axes. -/
lemma hept_reduce {Q : RegPoly 7} (hQ : Inscribed Q) (i0 X Y : Fin 3)
    (hsum : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f i0 + f X + f Y)
    (hall : ∀ i : Fin 3, i = i0 ∨ i = X ∨ i = Y) {ℓ : ℝ} (hℓ : ℓ = 0 ∨ ℓ = 1)
    (g0 : Q.vertex 0 i0 = ℓ) (g1 : Q.vertex 1 i0 = ℓ) (g4 : Q.vertex 4 i0 = 1 - ℓ) :
    Q.side = sHept4 ∨ Q.side = sHept5 ∨ Q.side = sHept6 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := trig7_bounds
  obtain ⟨c1, c2⟩ := c7_bounds
  obtain ⟨s1, s2⟩ := s7_bounds
  have hdb := hd_bounds
  have hdm := hd_mul
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := hept_uv Q i0
  rw [u0] at g0; rw [u1] at g1; rw [u4] at g4
  have hA0 : pA Q i0 = 0 := by
    have h : pA Q i0 * s7 = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right s7_pos.ne'
  have hB0 : pB Q i0 * (1 + c7) = 1 - 2 * ℓ := by rw [hA0] at g0; linarith
  have hB0sq : pB Q i0 ^ 2 = hd ^ 2 := by
    have h1 : (pB Q i0 * (1 + c7)) ^ 2 = (hd * (1 + c7)) ^ 2 := by
      rw [hB0, hdm]; rcases hℓ with rfl | rfl <;> norm_num
    rw [mul_pow, mul_pow] at h1
    exact mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < 1 + c7) 2).ne' h1
  -- the full axis does not hold V₂, V₃, V₅, V₆
  have hB0v : pB Q i0 = hd ∨ pB Q i0 = -hd := by
    rcases hℓ with rfl | rfl
    · left; have := hB0; nlinarith
    · right; have := hB0; nlinarith
  have nfull : ∀ j : ℤ, (j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6) → ¬ Lv (Q.vertex j i0) := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      [rw [u2]; rw [u3]; rw [u5]; rw [u6]] <;> rw [hA0] <;>
      rcases hB0v with hb | hb <;> rw [hb] <;> rintro (h | h) <;> nlinarith
  have cov : ∀ j : ℤ, (j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6) →
      Lv (Q.vertex j X) ∨ Lv (Q.vertex j Y) := by
    intro j hj
    obtain ⟨i, hi⟩ := vertex_cover hQ j
    rcases hall i with rfl | rfl | rfl
    · exact absurd hi (nfull j hj)
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨FA, FB, FAB⟩ := hept_paper_frame Q
  rw [hsum (fun i => pA Q i ^ 2)] at FA
  rw [hsum (fun i => pB Q i ^ 2)] at FB
  rw [hsum (fun i => pA Q i * pB Q i)] at FAB
  simp only [hA0] at FA FAB
  rw [hB0sq] at FB
  have F1 : pA Q X ^ 2 + pA Q Y ^ 2 = pB Q X ^ 2 + pB Q Y ^ 2 + hd ^ 2 := by linarith
  have F2 : pA Q X * pB Q X + pA Q Y * pB Q Y = 0 := by linarith
  have hR : Q.R ^ 2 = pA Q X ^ 2 + pA Q Y ^ 2 := by linarith
  rcases hept_case_analysis hQ X Y F1 F2 (cov 2 (by norm_num)) (cov 3 (by norm_num))
    (cov 5 (by norm_num)) (cov 6 (by norm_num)) with h | h | h
  · left; exact hept_side_I (by rw [hR]; exact h)
  · right; left; exact hept_side_II (by rw [hR]; exact h)
  · right; right; exact hept_side_III (by rw [hR]; exact h)

/-- **Theorem `thm:heptagon-classification`** (line 2421). -/
theorem heptagons : Claim.heptagons := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨i0, k, ℓ, hℓ, h0, h1, h4⟩ := hept_full_axis hP
    have hQ := RegPoly.shift_inscribed hP k
    have e := RegPoly.shift_vertex P k
    rw [← RegPoly.shift_side P k]
    have g0 : (P.shift k).vertex 0 i0 = ℓ := by rw [e]; simpa [add_comm] using h0
    have g1 : (P.shift k).vertex 1 i0 = ℓ := by rw [e]; simpa [add_comm] using h1
    have g4 : (P.shift k).vertex 4 i0 = 1 - ℓ := by rw [e]; simpa [add_comm] using h4
    fin_cases i0
    · exact hept_reduce hQ 0 1 2 (fun f => by ring) (by decide) hℓ g0 g1 g4
    · exact hept_reduce hQ 1 0 2 (fun f => by ring) (by decide) hℓ g0 g1 g4
    · exact hept_reduce hQ 2 0 1 (fun f => by ring) (by decide) hℓ g0 g1 g4
  · rintro (rfl | rfl | rfl)
    · exact hept4_mem
    · exact hept5_mem
    · exact hept6_mem

/-- **Table 1, `n = 7`.** -/
theorem table7 : Claim.table7 := heptagons

/-- The three heptagon sides are different: `s₄² < 0.2201 < 0.254 < s₅² < 0.256 < 0.3 < s₆²`. -/
theorem table7_distinct : Claim.table7_distinct := by
  obtain ⟨c1, c2⟩ := c7_bounds
  obtain ⟨s1, s2⟩ := s7_bounds
  obtain ⟨d1, d2⟩ := hd_bounds
  obtain ⟨h1, h2⟩ := heptRoot_bounds
  obtain ⟨-, -, -, -, -, -, b1, b2⟩ := trig7_bounds
  have p4 : 0 ≤ sHept4 := Real.sqrt_nonneg _
  have p5 : 0 ≤ sHept5 := by rw [← hept5Poly_side]; exact (side_pos (by norm_num) _).le
  have p6 : 0 ≤ sHept6 := by rw [← hept6Poly_side]; exact (side_pos (by norm_num) _).le
  -- squares
  have q4 : sHept4 ^ 2 < 0.2201 := by
    unfold sHept4
    have hq : 0 ≤ 2 / cos (π / 7) - 2 := by
      unfold c7 at c1 c2; rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    rw [Real.sq_sqrt hq]
    unfold c7 at c1 c2
    have : 2 / cos (π / 7) < 2.2201 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have e5 : sHept5 ^ 2 = 4 * hd ^ 2 * (1 + cos (3 * π / 7)) * s7 ^ 2 := by
    rw [← hept5Poly_side]
    simp only [RegPoly.side, hept5Poly, sinPoly_R]
    rw [show ((7 : ℕ) : ℝ) = 7 by norm_num, mul_pow, mul_pow, hR2_sq]
    have hb : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith [b7_pos])
    rw [mul_pow, hb]; unfold s7 b7; ring
  have e6 : sHept6 ^ 2 = 8 * heptRoot ^ 2 * s7 ^ 2 := by
    unfold sHept6 s7; rw [mul_pow, mul_pow, mul_pow, sqrt2_sq]; ring
  have hd2a : 0.2766 < hd ^ 2 := by nlinarith
  have hd2b : hd ^ 2 < 0.2773 := by nlinarith
  have s2a : 0.1880 < s7 ^ 2 := by nlinarith
  have s2b : s7 ^ 2 < 0.1885 := by nlinarith
  have H2a : 0.2002 < heptRoot ^ 2 := by nlinarith
  have q5a : 0.254 < sHept5 ^ 2 := by
    rw [e5]
    have m1 : 0.2766 * 1.2219 < hd ^ 2 * (1 + cos (3 * π / 7)) :=
      mul_lt_mul'' hd2a (by linarith) (by norm_num) (by norm_num)
    have m2 : 0.2766 * 1.2219 * 0.1880 < hd ^ 2 * (1 + cos (3 * π / 7)) * s7 ^ 2 :=
      mul_lt_mul'' m1 s2a (by norm_num) (by norm_num)
    nlinarith
  have q5b : sHept5 ^ 2 < 0.256 := by
    rw [e5]
    have m1 : hd ^ 2 * (1 + cos (3 * π / 7)) < 0.2773 * 1.2236 :=
      mul_lt_mul'' hd2b (by linarith) (by positivity) (by linarith [b7_pos])
    have m2 : hd ^ 2 * (1 + cos (3 * π / 7)) * s7 ^ 2 < 0.2773 * 1.2236 * 0.1885 :=
      mul_lt_mul'' m1 s2b (by have := b7_pos; unfold b7 at this; positivity) (by positivity)
    nlinarith
  have q6 : 0.3 < sHept6 ^ 2 := by
    rw [e6]
    have m : 0.2002 * 0.1880 < heptRoot ^ 2 * s7 ^ 2 :=
      mul_lt_mul'' H2a s2a (by norm_num) (by norm_num)
    nlinarith
  have h45 : sHept4 < sHept5 := lt_of_pow_lt_pow_left₀ 2 p5 (by linarith)
  have h56 : sHept5 < sHept6 := lt_of_pow_lt_pow_left₀ 2 p6 (by linarith)
  exact ⟨h45.ne, (h45.trans h56).ne, h56.ne⟩

end NgonsOnCube
