import NgonsOnCube.Hexagon

/-!
# Face contacts (paper Sec. 5, Lemma `lem:odd`, line 394)

Fix a coordinate `i`. Along the polygon, that coordinate is a sampled sinusoid:
`xᵢ(Vⱼ) = cᵢ + Mᵢ cos (2π (j - z)/n)` with `Mᵢ = √(aᵢ² + bᵢ²)` (`coord_sinusoid`).
A vertex on the face `xᵢ = 1` maximises the samples, and one on `xᵢ = 0` minimises them.
`near_of_max` shows that a maximiser lies within half a step of the peak `z` (mod `n`).
Everything else here is counting:

* `card_face_le_two`: a face holds at most two vertices (line 70, and the proof of
  `lem:odd`);
* `odd_pair_card_le_three`: **Lemma `lem:odd`, part 1**. For odd `n`, a pair of opposite
  faces holds at most three vertices;
* `card_le_sum_faces`: pigeonhole, since every vertex lies on some face;
* `atMostTwelve` (line 70) and `undecagon` (Corollary, line 411).

The pair structure (two adjacent vertices on one face, and the opposite vertex
`V_{i+k+1}` on the other: Lemma `lem:odd`, part 2) is `pair_center` and `single_center`.
`Nonagon.lean` and `Dodecagon.lean` use it.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Sinusoids sampled at integers -/

/-- Every real number is within `n/2` of an integer multiple of `n`. -/
lemma exists_int_near (t : ℝ) {n : ℝ} (hn : 0 < n) : ∃ q : ℤ, |t - q * n| ≤ n / 2 := by
  refine ⟨round (t / n), ?_⟩
  have h := abs_sub_round (t / n)
  have e : t - (round (t / n) : ℝ) * n = n * (t / n - round (t / n)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hn]
  calc n * |t / n - round (t / n)| ≤ n * (1 / 2) := by gcongr
    _ = n / 2 := by ring

lemma cos_period (t : ℝ) (q : ℤ) {n : ℝ} (hn : n ≠ 0) :
    cos (2 * π * (t - q * n) / n) = cos (2 * π * t / n) := by
  have : 2 * π * (t - q * n) / n = 2 * π * t / n - q * (2 * π) := by
    field_simp
  rw [this, cos_sub_int_mul_two_pi]

/-- `cos (2π s/n)` decreases in `|s|` for `|s| ≤ n/2` (strict version). -/
lemma cos_lt_of_abs_lt {n : ℝ} (hn : 0 < n) {s t : ℝ} (hs : |s| ≤ n / 2) (hts : |t| < |s|) :
    cos (2 * π * s / n) < cos (2 * π * t / n) := by
  rw [← cos_abs (2 * π * s / n), ← cos_abs (2 * π * t / n)]
  have e : ∀ u : ℝ, |2 * π * u / n| = 2 * π * |u| / n := by
    intro u
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hn]
  rw [e, e]
  apply cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hn]; nlinarith [pi_pos]
  · apply div_lt_div_of_pos_right _ hn
    nlinarith [pi_pos]

/-- **A maximiser of a sampled sinusoid lies within half a step of the peak.** -/
theorem near_of_max {n : ℕ} (hn : 0 < n) {c M z : ℝ} (hM : 0 < M) {F : ℤ → ℝ}
    (hF : ∀ j, F j = c + M * cos (2 * π * (j - z) / n)) {j₀ : ℤ}
    (hmax : ∀ j, F j ≤ F j₀) :
    ∃ q : ℤ, |(j₀ : ℝ) - z - q * n| ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, hq⟩ := exists_int_near ((j₀ : ℝ) - z) hn'
  refine ⟨q, ?_⟩
  by_contra hcon
  push Not at hcon
  have hm : |((round z : ℤ) : ℝ) - z| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round z
  have h1 := hmax (round z)
  rw [hF, hF] at h1
  have hper := cos_period ((j₀ : ℝ) - z) q hn'.ne'
  have hlt : cos (2 * π * ((j₀ : ℝ) - z - q * n) / n) < cos (2 * π * (((round z : ℤ) : ℝ) - z) / n) :=
    cos_lt_of_abs_lt hn' hq (lt_of_le_of_lt hm hcon)
  rw [hper] at hlt
  nlinarith [mul_lt_mul_of_pos_left hlt hM]

/-- Each coordinate of a regular polygon is a sampled sinusoid of amplitude `√(aᵢ²+bᵢ²)`. -/
theorem coord_sinusoid {n : ℕ} (hn : n ≠ 0) (P : RegPoly n) (i : Fin 3) :
    ∃ z : ℝ, ∀ j : ℤ,
      P.vertex j i = P.c i + √(P.a i ^ 2 + P.b i ^ 2) * cos (2 * π * (j - z) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  by_cases h0 : P.a i = 0 ∧ P.b i = 0
  · refine ⟨0, fun j => ?_⟩
    rw [RegPoly.vertex_apply, h0.1, h0.2]; simp
  · set w : ℂ := ⟨P.a i, P.b i⟩
    have hw : w ≠ 0 := by
      intro hw; apply h0; exact ⟨congrArg Complex.re hw, congrArg Complex.im hw⟩
    have hnorm : ‖w‖ = √(P.a i ^ 2 + P.b i ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [w]; ring
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcos : P.a i = ‖w‖ * cos (Complex.arg w) := by
      rw [Complex.cos_arg hw]; field_simp; rfl
    have hsin : P.b i = ‖w‖ * sin (Complex.arg w) := by
      rw [Complex.sin_arg]; field_simp; rfl
    refine ⟨n * Complex.arg w / (2 * π), fun j => ?_⟩
    have e : 2 * π * ((j : ℝ) - n * Complex.arg w / (2 * π)) / n
        = RegPoly.angle n j - Complex.arg w := by
      unfold RegPoly.angle; field_simp
    rw [RegPoly.vertex_apply, e, cos_sub, ← hnorm, hcos, hsin]
    ring

/-! ### Counting integers near a point, modulo `n` -/

/-- If every element of `S ⊆ [0, n)` lies within `1/2` of `w` modulo `n`, then `S` has at
most as many elements as there are integers in `[w - 1/2, w + 1/2]`. -/
lemma card_le_of_near {n : ℕ} (hn : 0 < n) (w : ℝ) (S : Finset ℤ)
    (hS : ∀ j ∈ S, 0 ≤ j ∧ j < n)
    (hnear : ∀ j ∈ S, ∃ q : ℤ, |(j : ℝ) - w - q * n| ≤ 1 / 2) :
    S.card ≤ (Finset.Icc ⌈w - 1 / 2⌉ ⌊w + 1 / 2⌋).card := by
  classical
  let rep : ℤ → ℤ := fun j => if h : ∃ q : ℤ, |(j : ℝ) - w - q * n| ≤ 1 / 2
    then j - h.choose * n else j
  have hrep : ∀ j ∈ S, ∃ q : ℤ, rep j = j - q * n ∧ |((rep j : ℤ) : ℝ) - w| ≤ 1 / 2 := by
    intro j hj
    have h := hnear j hj
    refine ⟨h.choose, by simp only [rep]; exact dite_eq_left h, ?_⟩
    simp only [rep]; rw [dite_eq_left h]
    have := h.choose_spec
    push_cast
    convert this using 2; ring
  apply Finset.card_le_card_of_injOn rep
  · intro j hj
    obtain ⟨q, -, hq⟩ := hrep j hj
    rw [abs_le] at hq
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by linarith)
    · exact Int.le_floor.mpr (by linarith)
  · intro j hj k hk hjk
    obtain ⟨q, hq, -⟩ := hrep j hj
    obtain ⟨q', hq', -⟩ := hrep k hk
    have hjS := hS j hj
    have hkS := hS k hk
    have e0 : j - q * n = k - q' * n := by rw [← hq, ← hq']; exact hjk
    have e : j - k = (q - q') * n := by linarith
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hqq : q - q' = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (q - q') * (n : ℤ) ≤ -n := by nlinarith
        linarith [hjS.1, hkS.2]
      · have : (q - q') * (n : ℤ) ≥ n := by nlinarith
        linarith [hjS.2, hkS.1]
    rw [hqq, zero_mul] at e
    linarith

/-- At most two integers lie in a closed interval of length `1`. -/
lemma card_Icc_near_le_two (w : ℝ) : (Finset.Icc ⌈w - 1 / 2⌉ ⌊w + 1 / 2⌋).card ≤ 2 := by
  rw [Int.card_Icc]
  have h1 : (⌊w + 1 / 2⌋ : ℝ) ≤ w + 1 / 2 := Int.floor_le _
  have h2 : w - 1 / 2 ≤ (⌈w - 1 / 2⌉ : ℝ) := Int.le_ceil _
  have h3 : ⌊w + 1 / 2⌋ - ⌈w - 1 / 2⌉ ≤ 1 := by
    have : ((⌊w + 1 / 2⌋ - ⌈w - 1 / 2⌉ : ℤ) : ℝ) ≤ 1 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- If the interval contains two integers, `w` is a half-integer. -/
lemma half_of_two_le_card (w : ℝ) (h : 2 ≤ (Finset.Icc ⌈w - 1 / 2⌉ ⌊w + 1 / 2⌋).card) :
    ∃ k : ℤ, w = k + 1 / 2 := by
  rw [Int.card_Icc] at h
  have hd : ⌈w - 1 / 2⌉ + 1 ≤ ⌊w + 1 / 2⌋ := by omega
  refine ⟨⌈w - 1 / 2⌉, ?_⟩
  have h1 : (⌊w + 1 / 2⌋ : ℝ) ≤ w + 1 / 2 := Int.floor_le _
  have h2 : w - 1 / 2 ≤ (⌈w - 1 / 2⌉ : ℝ) := Int.le_ceil _
  have h3 : ((⌈w - 1 / 2⌉ : ℤ) : ℝ) + 1 ≤ ⌊w + 1 / 2⌋ := by exact_mod_cast hd
  linarith

/-- Around an integer, the interval contains only that integer. -/
lemma card_Icc_int (k : ℤ) : (Finset.Icc ⌈(k : ℝ) - 1 / 2⌉ ⌊(k : ℝ) + 1 / 2⌋).card ≤ 1 := by
  have h1 : ⌊(k : ℝ) + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have h2 : ⌈(k : ℝ) - 1 / 2⌉ = k := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith
  rw [h1, h2]; simp

/-! ### Vertices on a face -/

variable {n : ℕ}

/-- Indices `j ∈ [0, n)` of the vertices on the face `xᵢ = v`. -/
def faceSet (P : RegPoly n) (i : Fin 3) (v : ℝ) : Finset ℤ :=
  (Finset.Ico 0 (n : ℤ)).filter (fun j => P.vertex j i = v)

lemma mem_faceSet {P : RegPoly n} {i : Fin 3} {v : ℝ} {j : ℤ} :
    j ∈ faceSet P i v ↔ (0 ≤ j ∧ j < n) ∧ P.vertex j i = v := by
  simp [faceSet]

lemma inCube_vertex {P : RegPoly n} (hP : Inscribed P) (j : ℤ) : InCube (P.vertex j) :=
  inCube_of_onSurface (hP.1 j)

/-- If coordinate `i` is constant along the polygon, neither face of axis `i` holds a vertex
(otherwise every vertex would lie on that face). -/
lemma faceSet_eq_empty_of_coeffs_zero {P : RegPoly n} (hP : Inscribed P) {i : Fin 3}
    (h : P.a i ^ 2 + P.b i ^ 2 = 0) {v : ℝ} (hv : v = 0 ∨ v = 1) : faceSet P i v = ∅ := by
  have ha : P.a i = 0 := by nlinarith [sq_nonneg (P.a i), sq_nonneg (P.b i)]
  have hb : P.b i = 0 := by nlinarith [sq_nonneg (P.a i), sq_nonneg (P.b i)]
  have hconst : ∀ j, P.vertex j i = P.c i := by
    intro j; rw [RegPoly.vertex_apply, ha, hb]; ring
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_faceSet] at hj
  apply hP.2
  rcases hv with rfl | rfl
  · refine ⟨⟨i, false⟩, fun k => ⟨inCube_vertex hP k, ?_⟩⟩
    simp only [Face.level]; rw [hconst, ← hconst j, hj.2]; simp
  · refine ⟨⟨i, true⟩, fun k => ⟨inCube_vertex hP k, ?_⟩⟩
    simp only [Face.level]; rw [hconst, ← hconst j, hj.2]; simp

/-- A vertex on the face `xᵢ = 1` is within half a step of the peak `z`. -/
lemma near_of_mem_top {P : RegPoly n} (hn : 0 < n) (hP : Inscribed P) {i : Fin 3}
    (hM : 0 < P.a i ^ 2 + P.b i ^ 2) {z : ℝ}
    (hz : ∀ j : ℤ, P.vertex j i = P.c i + √(P.a i ^ 2 + P.b i ^ 2) * cos (2 * π * (j - z) / n))
    {j : ℤ} (hj : j ∈ faceSet P i 1) : ∃ q : ℤ, |(j : ℝ) - z - q * n| ≤ 1 / 2 := by
  apply near_of_max hn (Real.sqrt_pos.mpr hM) hz
  intro k
  rw [(mem_faceSet.1 hj).2]
  exact ((inCube_vertex hP k) i).2

/-- A vertex on the face `xᵢ = 0` is within half a step of the trough `z + n/2`. -/
lemma near_of_mem_bot {P : RegPoly n} (hn : 0 < n) (hP : Inscribed P) {i : Fin 3}
    (hM : 0 < P.a i ^ 2 + P.b i ^ 2) {z : ℝ}
    (hz : ∀ j : ℤ, P.vertex j i = P.c i + √(P.a i ^ 2 + P.b i ^ 2) * cos (2 * π * (j - z) / n))
    {j : ℤ} (hj : j ∈ faceSet P i 0) :
    ∃ q : ℤ, |(j : ℝ) - (z + n / 2) - q * n| ≤ 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply near_of_max (F := fun k => -P.vertex k i) (c := -P.c i) hn (Real.sqrt_pos.mpr hM)
  · intro k
    rw [hz]
    have : 2 * π * ((k : ℝ) - (z + n / 2)) / n = 2 * π * (k - z) / n - π := by
      field_simp; ring
    rw [this, cos_sub_pi]; ring
  · intro k
    simp only [(mem_faceSet.1 hj).2, neg_zero, neg_nonpos]
    exact ((inCube_vertex hP k) i).1

/-- **A face holds at most two vertices** (line 70). -/
theorem card_face_le_two {P : RegPoly n} (hn : 0 < n) (hP : Inscribed P) (i : Fin 3)
    {v : ℝ} (hv : v = 0 ∨ v = 1) : (faceSet P i v).card ≤ 2 := by
  rcases (add_nonneg (sq_nonneg (P.a i)) (sq_nonneg (P.b i))).eq_or_lt with h | h
  · rw [faceSet_eq_empty_of_coeffs_zero hP h.symm hv]; simp
  · obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
    rcases hv with rfl | rfl
    · exact (card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
        (fun j hj => near_of_mem_bot hn hP h hz hj)).trans (card_Icc_near_le_two _)
    · exact (card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
        (fun j hj => near_of_mem_top hn hP h hz hj)).trans (card_Icc_near_le_two _)

/-- **Lemma `lem:odd`, part 1** (line 394): for odd `n`, a pair of opposite faces holds
at most three vertices. -/
theorem odd_pair_card_le_three {P : RegPoly n} (hP : Inscribed P) (hodd : Odd n) (i : Fin 3) :
    (faceSet P i 0).card + (faceSet P i 1).card ≤ 3 := by
  have hn : 0 < n := hodd.pos
  rcases (add_nonneg (sq_nonneg (P.a i)) (sq_nonneg (P.b i))).eq_or_lt with h | h
  · rw [faceSet_eq_empty_of_coeffs_zero hP h.symm (Or.inl rfl),
      faceSet_eq_empty_of_coeffs_zero hP h.symm (Or.inr rfl)]; simp
  obtain ⟨z, hz⟩ := coord_sinusoid hn.ne' P i
  obtain ⟨m, hm⟩ := hodd
  have h0 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_bot hn hP h hz hj)
  have h1 := card_le_of_near hn _ _ (fun j hj => (mem_faceSet.1 hj).1)
    (fun j hj => near_of_mem_top hn hP h hz hj)
  have h0' := card_Icc_near_le_two (z + n / 2)
  have h1' := card_Icc_near_le_two z
  have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  -- two vertices on the bottom face force the top face to hold at most one
  have hA : 2 ≤ (faceSet P i 0).card → (faceSet P i 1).card ≤ 1 := by
    intro h2
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h2.trans h0)
    have hzk : z = ((k - m : ℤ) : ℝ) := by push_cast; linarith
    rw [hzk] at h1
    exact h1.trans (card_Icc_int _)
  have hB : 2 ≤ (faceSet P i 1).card → (faceSet P i 0).card ≤ 1 := by
    intro h2
    obtain ⟨k, hk⟩ := half_of_two_le_card _ (h2.trans h1)
    have hzk : z + n / 2 = ((k + m + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [hzk] at h0
    exact h0.trans (card_Icc_int _)
  omega

/-! ### Pigeonhole -/

/-- Every vertex lies on some face, so `n ≤ ∑ᵢ (#bottom face + #top face)`. -/
theorem card_le_sum_faces {P : RegPoly n} (hP : Inscribed P) :
    n ≤ ∑ i : Fin 3, ((faceSet P i 0).card + (faceSet P i 1).card) := by
  classical
  have hsub : Finset.Ico 0 (n : ℤ) ⊆
      Finset.univ.biUnion (fun i : Fin 3 => faceSet P i 0 ∪ faceSet P i 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨f, hf⟩ := hP.1 j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨f.axis, ?_⟩
    have := hf.2
    cases hft : f.top
    · left; rw [mem_faceSet]; exact ⟨hj, by simpa [Face.level, hft] using this⟩
    · right; rw [mem_faceSet]; exact ⟨hj, by simpa [Face.level, hft] using this⟩
  have hcard : (Finset.Ico 0 (n : ℤ)).card = n := by simp
  calc n = (Finset.Ico 0 (n : ℤ)).card := hcard.symm
    _ ≤ (Finset.univ.biUnion (fun i : Fin 3 => faceSet P i 0 ∪ faceSet P i 1)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 3, (faceSet P i 0 ∪ faceSet P i 1).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin 3, ((faceSet P i 0).card + (faceSet P i 1).card) :=
        Finset.sum_le_sum (fun i _ => Finset.card_union_le _ _)

/-- **Folklore puzzle** (line 70): at most two vertices per face, so `n ≤ 12`. -/
theorem atMostTwelve : Claim.atMostTwelve := by
  rintro n hn ⟨s, P, hP, -⟩
  have h := card_le_sum_faces hP
  have hn0 : 0 < n := by omega
  simp only [Fin.sum_univ_three] at h
  have := card_face_le_two hn0 hP 0 (Or.inl rfl)
  have := card_face_le_two hn0 hP 1 (Or.inl rfl)
  have := card_face_le_two hn0 hP 2 (Or.inl rfl)
  have := card_face_le_two hn0 hP 0 (Or.inr rfl)
  have := card_face_le_two hn0 hP 1 (Or.inr rfl)
  have := card_face_le_two hn0 hP 2 (Or.inr rfl)
  omega

/-- For odd `n`, at most nine vertices: `n ≤ 9`. -/
theorem odd_le_nine {P : RegPoly n} (hP : Inscribed P) (hodd : Odd n) : n ≤ 9 := by
  have h := card_le_sum_faces hP
  simp only [Fin.sum_univ_three] at h
  have := odd_pair_card_le_three hP hodd 0
  have := odd_pair_card_le_three hP hodd 1
  have := odd_pair_card_le_three hP hodd 2
  omega

/-- **Corollary** (line 411): the undecagon cannot be inscribed. -/
theorem undecagon : Claim.undecagon := by
  rw [Claim.undecagon, Set.eq_empty_iff_forall_notMem]
  rintro s ⟨P, hP, -⟩
  have := odd_le_nine hP ⟨5, rfl⟩
  omega

/-- **Table 1, `n = 11`.** -/
theorem table11 : Claim.table11 := undecagon

end NgonsOnCube
