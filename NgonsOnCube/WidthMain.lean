import NgonsOnCube.WidthStat

/-!
# Proof of the diagonal-width lemma

Lemma `lem:decagonwidth` (paper line 2033), proved as in Appendix `app:decagonwidth`
(lines 3186–3330).

* `width_core`: at a minimizing frame whose normal has nonzero components of equal sign,
  `mval < τ` is impossible. The steps are those of the paper: rows are short (`row_small`),
  maxima are not tied (`tie_bound`), the cyclic gaps are `108°, 108°, 144°` (`gap`), the
  minimizer is stationary (else `descent` lowers `mval`), the stationarity weights are
  positive, the matrix `S` is positive definite, and `compare_pattern` gives `τ ≤ mval`.
* `width_ge`: every frame has `τ ≤ mval`. A minimizer exists by compactness, and flipping
  coordinate signs makes the normal components of equal sign without changing `mval`.
* `decagonWidth`: the statement `Claim.decagonWidth` of `Statements.lean`.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

lemma row_bound {U V : Pt} (i : Fin 3) : cos (π / 10) * √(U i ^ 2 + V i ^ 2) ≤ mval U V := by
  obtain ⟨φ, hU, hV⟩ := polar (U i) (V i)
  have hd := dval_polar hU hV (round (φ / (π / 5)))
  have h1 := cos_ge_tenth (eps_bound φ)
  have h2 := le_mval U V i (round (φ / (π / 5)))
  rw [hd] at h2
  have hr : 0 ≤ √(U i ^ 2 + V i ^ 2) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hr]

/-- If `mval < τ`, every row is shorter than `w₀`, so `nᵢ² > k₀²` (paper line 3211). -/
lemma row_small {U V : Pt} (hF : IsFrame U V) (hlt : mval U V < tau) (i : Fin 3) :
    k0 ^ 2 < nrm U V i ^ 2 := by
  have h := row_bound (U := U) (V := V) i
  have hc := cos_pi_div_ten_pos
  have hw := w0_mul
  have hr : √(U i ^ 2 + V i ^ 2) < w0 := by
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_left h' hc.le
    nlinarith
  have hr2 : (√(U i ^ 2 + V i ^ 2)) ^ 2 < w0 ^ 2 :=
    pow_lt_pow_left₀ hr (Real.sqrt_nonneg _) (by norm_num)
  rw [sq_sqrt (by positivity), row_sq hF] at hr2
  have := k0_sq_add_w0_sq
  linarith

lemma pair_cos {ri rj ni nj c' : ℝ} (hri : 0 < ri) (hrj : 0 < rj) (hri2 : ri ^ 2 = 1 - ni ^ 2)
    (hrj2 : rj ^ 2 = 1 - nj ^ 2) (hnn : 0 < ni * nj) (hA : k0 ^ 2 < ni ^ 2)
    (hB : k0 ^ 2 < nj ^ 2) (hAB : ni ^ 2 + nj ^ 2 < 1 - k0 ^ 2)
    (hc : ri * rj * c' = -(ni * nj)) : -cos (π / 5) < c' ∧ c' < -sin (π / 10) := by
  obtain ⟨b1, b2⟩ := nn_bounds hA hB hAB
  have hQ : 0 < ri * rj := mul_pos hri hrj
  have hP2 : (ni * nj) ^ 2 = ni ^ 2 * nj ^ 2 := by ring
  have hQ2 : (ri * rj) ^ 2 = (1 - ni ^ 2) * (1 - nj ^ 2) := by rw [mul_pow, hri2, hrj2]
  have hs : 0 < sin (π / 10) := by linarith [s_bounds.1]
  have hC : 0 < cos (π / 5) := by linarith [C_bounds.1]
  have h1 : sin (π / 10) * (ri * rj) < ni * nj := by
    by_contra h
    push Not at h
    have : (ni * nj) ^ 2 ≤ (sin (π / 10) * (ri * rj)) ^ 2 := pow_le_pow_left₀ hnn.le h 2
    have e : (sin (π / 10) * (ri * rj)) ^ 2 = sin (π / 10) ^ 2 * ((1 - ni ^ 2) * (1 - nj ^ 2)) := by
      rw [mul_pow, hQ2]
    rw [hP2, e] at this
    linarith
  have h2 : ni * nj < cos (π / 5) * (ri * rj) := by
    by_contra h
    push Not at h
    have : (cos (π / 5) * (ri * rj)) ^ 2 ≤ (ni * nj) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have e : (cos (π / 5) * (ri * rj)) ^ 2 = cos (π / 5) ^ 2 * ((1 - ni ^ 2) * (1 - nj ^ 2)) := by
      rw [mul_pow, hQ2]
    rw [hP2, e] at this
    linarith
  constructor
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hQ.le
    nlinarith
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hQ.le
    nlinarith

/-- The cyclic gap patterns (paper line 3262): gaps in `{3, 4, 6, 7}` summing to `0 mod 10`
are `3, 3, 4` in some order or `7, 7, 6` in some order. -/
lemma gap_orient (a b c : ℤ)
    (h1 : (b - a) % 10 = 3 ∨ (b - a) % 10 = 4 ∨ (b - a) % 10 = 6 ∨ (b - a) % 10 = 7)
    (h2 : (c - b) % 10 = 3 ∨ (c - b) % 10 = 4 ∨ (c - b) % 10 = 6 ∨ (c - b) % 10 = 7)
    (h3 : (a - c) % 10 = 3 ∨ (a - c) % 10 = 4 ∨ (a - c) % 10 = 6 ∨ (a - c) % 10 = 7) :
    (((b - a) % 10 = 3 ∨ (b - a) % 10 = 4) ∧ ((c - b) % 10 = 3 ∨ (c - b) % 10 = 4) ∧
        ((a - c) % 10 = 3 ∨ (a - c) % 10 = 4)) ∨
      (((b - a) % 10 = 6 ∨ (b - a) % 10 = 7) ∧ ((c - b) % 10 = 6 ∨ (c - b) % 10 = 7) ∧
        ((a - c) % 10 = 6 ∨ (a - c) % 10 = 7)) := by
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    first
    | (exfalso; omega)
    | exact Or.inl ⟨by omega, by omega, by omega⟩
    | exact Or.inr ⟨by omega, by omega, by omega⟩

lemma gap_pattern (a b c : ℤ)
    (h1 : (b - a) % 10 = 3 ∨ (b - a) % 10 = 4 ∨ (b - a) % 10 = 6 ∨ (b - a) % 10 = 7)
    (h2 : (c - b) % 10 = 3 ∨ (c - b) % 10 = 4 ∨ (c - b) % 10 = 6 ∨ (c - b) % 10 = 7)
    (h3 : (a - c) % 10 = 3 ∨ (a - c) % 10 = 4 ∨ (a - c) % 10 = 6 ∨ (a - c) % 10 = 7) :
    (a % 10 = (b - 3) % 10 ∧ c % 10 = (b + 3) % 10) ∨
      (c % 10 = (b - 3) % 10 ∧ a % 10 = (b + 3) % 10) ∨
      (c % 10 = (a - 3) % 10 ∧ b % 10 = (a + 3) % 10) ∨
      (b % 10 = (a - 3) % 10 ∧ c % 10 = (a + 3) % 10) ∨
      (b % 10 = (c - 3) % 10 ∧ a % 10 = (c + 3) % 10) ∨
      (a % 10 = (c - 3) % 10 ∧ b % 10 = (c + 3) % 10) := by
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    first
    | (exfalso; omega)
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))

/-- **The minimizer argument.** -/
theorem width_core {U V : Pt} (hF : IsFrame U V)
    (hmin : ∀ U' V' : Pt, IsFrame U' V' → mval U V ≤ mval U' V')
    (hs01 : 0 < nrm U V 0 * nrm U V 1) (hs12 : 0 < nrm U V 1 * nrm U V 2)
    (hs20 : 0 < nrm U V 2 * nrm U V 0) (hlt : mval U V < tau) : False := by
  obtain ⟨hUU, hVV, hUV⟩ := hF.sums
  have hn2 : ∀ i, k0 ^ 2 < nrm U V i ^ 2 := fun i => row_small hF hlt i
  have hnsum := nrm_sq_sum hF
  have hn1 : ∀ i, nrm U V i ^ 2 < 1 := by
    have := k0_bounds.1
    have h0 := hn2 0; have h1 := hn2 1; have h2 := hn2 2
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
  choose φ hφ using fun i => polar (U i) (V i)
  set r : Fin 3 → ℝ := fun i => √(U i ^ 2 + V i ^ 2) with hr_def
  have hU : ∀ i, U i = r i * cos (φ i) := fun i => (hφ i).1
  have hV : ∀ i, V i = r i * sin (φ i) := fun i => (hφ i).2
  have hr2 : ∀ i, r i ^ 2 = 1 - nrm U V i ^ 2 := by
    intro i; simp only [hr_def]; rw [sq_sqrt (by positivity)]; exact row_sq hF i
  have hrpos : ∀ i, 0 < r i := by
    intro i
    have h1 : 0 < r i ^ 2 := by rw [hr2]; linarith [hn1 i]
    have h0 : 0 ≤ r i := Real.sqrt_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; simp at h1
  set K : Fin 3 → ℤ := fun i => round (φ i / (π / 5)) with hK_def
  have hdv : ∀ i (j : ℤ), dval U V i j = r i * cos (φ i - j * π / 5) :=
    fun i j => dval_polar (hU i) (hV i) j
  -- no ties
  have hε : ∀ i, |φ i - K i * π / 5| < π / 10 := by
    intro i
    rcases (show |φ i - (K i : ℝ) * π / 5| ≤ π / 10 from eps_bound (φ i)).lt_or_eq with h | h
    · exact h
    · exfalso
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ π / 10)).1 h with h' | h'
      · have h0 : dval U V i (K i - 2) = 0 := by
          rw [hdv]
          have : φ i - ((K i - 2 : ℤ) : ℝ) * π / 5 = π / 2 := by push_cast; linarith
          rw [this, cos_pi_div_two, mul_zero]
        linarith [tie_bound hF i _ h0]
      · have h0 : dval U V i (K i + 2) = 0 := by
          rw [hdv]
          have : φ i - ((K i + 2 : ℤ) : ℝ) * π / 5 = -(π / 2) := by push_cast; linarith
          rw [this, cos_neg, cos_pi_div_two, mul_zero]
        linarith [tie_bound hF i _ h0]
  -- the maxima
  have hcos_pos : 0 < cos (π / 10) := cos_pi_div_ten_pos
  have hhv : ∀ i, dval U V i (K i) = r i * cos (φ i - K i * π / 5) := fun i => hdv i (K i)
  have hhpos : ∀ i, 0 < dval U V i (K i) := fun i => by
    rw [hhv]; exact mul_pos (hrpos i) (lt_trans hcos_pos (cos_gt_tenth (hε i)))
  have hhle : ∀ i, dval U V i (K i) ≤ mval U V := fun i => le_mval U V i (K i)
  have huniq : ∀ i (j : ℤ), j % 10 ≠ K i % 10 → dval U V i j < dval U V i (K i) := by
    intro i j hj
    rw [hdv, hhv]
    have h1 := dval_lt_of_ne (hrpos i) (K i) (hε i) j hj
    have h2 := mul_lt_mul_of_pos_left (cos_gt_tenth (hε i)) (hrpos i)
    linarith
  -- angles between rows
  have hcos : ∀ i j, i ≠ j → r i * r j * cos (φ j - φ i) = -(nrm U V i * nrm U V j) := by
    intro i j hij
    rw [← row_off hF hij, hU i, hU j, hV i, hV j, cos_sub]; ring
  have hsin01 : U 0 * V 1 - V 0 * U 1 = r 0 * r 1 * sin (φ 1 - φ 0) := by
    rw [hU 0, hU 1, hV 0, hV 1, sin_sub]; ring
  have hφK : ∀ i, φ i = K i * π / 5 + (φ i - K i * π / 5) := fun i => by ring
  have range : ∀ i j, i ≠ j → nrm U V i ^ 2 + nrm U V j ^ 2 < 1 - k0 ^ 2 →
      0 < nrm U V i * nrm U V j →
      -cos (π / 5) < cos (φ j - φ i) ∧ cos (φ j - φ i) < -sin (π / 10) :=
    fun i j hij hAB hnn => pair_cos (hrpos i) (hrpos j) (hr2 i) (hr2 j) hnn (hn2 i) (hn2 j)
      hAB (hcos i j hij)
  have r01 := range 0 1 (by decide) (by linarith [hn2 2]) hs01
  have r12 := range 1 2 (by decide) (by linarith [hn2 0]) hs12
  have r20 := range 2 0 (by decide) (by linarith [hn2 1]) hs20
  have g01 := gap (hφK 0) (hφK 1) (hε 0) (hε 1) r01.1 r01.2
  have g12 := gap (hφK 1) (hφK 2) (hε 1) (hε 2) r12.1 r12.2
  have g20 := gap (hφK 2) (hφK 0) (hε 2) (hε 0) r20.1 r20.2
  -- the vectors gᵢ = uᵢ × eᵢ
  set g : Fin 3 → Pt := fun i => cross (qv U V (K i)) (ebasis i) with hg
  set D := dot (g 0) (cross (g 1) (g 2)) with hD_def
  by_cases hD : D = 0
  swap
  · -- not stationary: a rotation lowers every maximum
    obtain ⟨w0', w1', w2'⟩ := cramer_dot (g 0) (g 1) (g 2)
    set w := cross (g 1) (g 2) + cross (g 2) (g 0) + cross (g 0) (g 1) with hw_def
    have hw0 := dot_self_nonneg w
    have hD2 : 0 < D ^ 2 := by positivity
    set T := D ^ 2 + dot w w with hT_def
    have hT : 0 < T := by linarith
    set k : Pt := (-(D / T)) • w with hk_def
    have hke : ∀ x : Pt, dot k x = -(D / T) * dot w x := by
      intro x; simp only [hk_def, dot, Pi.smul_apply, smul_eq_mul]; ring
    have hkk : dot k k ≤ 1 := by
      have e : dot k k = D ^ 2 * dot w w / T ^ 2 := by
        rw [hke]; simp only [hk_def, dot, Pi.smul_apply, smul_eq_mul]; field_simp; ring
      rw [e, div_le_one (by positivity)]
      nlinarith
    have hneg0 : dot k (g 0) < 0 := by
      rw [hke, w0']; have : 0 < D ^ 2 / T := by positivity
      have e : -(D / T) * D = -(D ^ 2 / T) := by ring
      linarith
    have hneg1 : dot k (g 1) < 0 := by
      rw [hke, w1']; have : 0 < D ^ 2 / T := by positivity
      have e : -(D / T) * D = -(D ^ 2 / T) := by ring
      linarith
    have hneg2 : dot k (g 2) < 0 := by
      rw [hke, w2']; have : 0 < D ^ 2 / T := by positivity
      have e : -(D / T) * D = -(D ^ 2 / T) := by ring
      linarith
    have hneg : ∀ i, cross k (qv U V (K i)) i < 0 := by
      intro i
      rw [← dot_cross_ebasis]
      fin_cases i
      · exact hneg0
      · exact hneg1
      · exact hneg2
    obtain ⟨U', V', hF', hlt'⟩ := descent hF K (mval U V) k hkk hhle
      (fun i j hj => lt_of_lt_of_le (huniq i j hj) (hhle i)) hneg
    exact absurd (hmin U' V' hF') (not_le.2 hlt')
  · -- stationary
    set n := nrm U V with hn_def
    set ax : Fin 3 → ℝ := fun i => cos (K i * π / 5) with hax
    set ay : Fin 3 → ℝ := fun i => sin (K i * π / 5) with hay
    set μ0 := dot n (cross (g 1) (g 2))
    set μ1 := dot n (cross (g 2) (g 0))
    set μ2 := dot n (cross (g 0) (g 1))
    have hmu0 : μ0 = n 1 * n 2 * sin ((K 2 - K 1 : ℤ) * π / 5) := by
      have := mu_id U V (ax 1) (ay 1) (ax 2) (ay 2) 1 2
      calc μ0 = _ := this
        _ = _ := by rw [← det_dirs]
    have hmu1 : μ1 = n 2 * n 0 * sin ((K 0 - K 2 : ℤ) * π / 5) := by
      have := mu_id U V (ax 2) (ay 2) (ax 0) (ay 0) 2 0
      calc μ1 = _ := this
        _ = _ := by rw [← det_dirs]
    have hmu2 : μ2 = n 0 * n 1 * sin ((K 1 - K 0 : ℤ) * π / 5) := by
      have := mu_id U V (ax 0) (ay 0) (ax 1) (ay 1) 0 1
      calc μ2 = _ := this
        _ = _ := by rw [← det_dirs]
    have hcomp : ∀ l, μ0 * g 0 l + μ1 * g 1 l + μ2 * g 2 l = 0 := by
      intro l
      have := cramer_cyc n (g 0) (g 1) (g 2) l
      rw [← hD_def, hD, zero_mul] at this
      exact this
    clear_value μ0 μ1 μ2
    -- orientation: all three gaps turn the same way
    have hall : (((K 1 - K 0) % 10 = 3 ∨ (K 1 - K 0) % 10 = 4) ∧
        ((K 2 - K 1) % 10 = 3 ∨ (K 2 - K 1) % 10 = 4) ∧
        ((K 0 - K 2) % 10 = 3 ∨ (K 0 - K 2) % 10 = 4)) ∨
        (((K 1 - K 0) % 10 = 6 ∨ (K 1 - K 0) % 10 = 7) ∧
        ((K 2 - K 1) % 10 = 6 ∨ (K 2 - K 1) % 10 = 7) ∧
        ((K 0 - K 2) % 10 = 6 ∨ (K 0 - K 2) % 10 = 7)) :=
      gap_orient (K 0) (K 1) (K 2) g01.1 g12.1 g20.1
    obtain ⟨σ, hσ01, hσ12, hσ20⟩ : ∃ σ : ℝ, 0 < σ * sin ((K 1 - K 0 : ℤ) * π / 5) ∧
        0 < σ * sin ((K 2 - K 1 : ℤ) * π / 5) ∧ 0 < σ * sin ((K 0 - K 2 : ℤ) * π / 5) := by
      rcases hall with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact ⟨1, by simpa using sin_res.1 a, by simpa using sin_res.1 b,
          by simpa using sin_res.1 c⟩
      · refine ⟨-1, ?_, ?_, ?_⟩
        · have := sin_res.2 a; linarith
        · have := sin_res.2 b; linarith
        · have := sin_res.2 c; linarith
    set lam : Fin 3 → ℝ := ![σ * μ0, σ * μ1, σ * μ2] with hlam_def
    have l0 : lam 0 = σ * μ0 := rfl
    have l1 : lam 1 = σ * μ1 := rfl
    have l2 : lam 2 = σ * μ2 := rfl
    have hlam0 : 0 < lam 0 := by
      rw [l0, hmu0]
      have e : σ * (n 1 * n 2 * sin ((K 2 - K 1 : ℤ) * π / 5))
          = (n 1 * n 2) * (σ * sin ((K 2 - K 1 : ℤ) * π / 5)) := by ring
      rw [e]; exact mul_pos hs12 hσ12
    have hlam1 : 0 < lam 1 := by
      rw [l1, hmu1]
      have e : σ * (n 2 * n 0 * sin ((K 0 - K 2 : ℤ) * π / 5))
          = (n 2 * n 0) * (σ * sin ((K 0 - K 2 : ℤ) * π / 5)) := by ring
      rw [e]; exact mul_pos hs20 hσ20
    have hlam2 : 0 < lam 2 := by
      rw [l2, hmu2]
      have e : σ * (n 0 * n 1 * sin ((K 1 - K 0 : ℤ) * π / 5))
          = (n 0 * n 1) * (σ * sin ((K 1 - K 0 : ℤ) * π / 5)) := by ring
      rw [e]; exact mul_pos hs01 hσ01
    have hlam : ∀ i, 0 < lam i := by
      intro i; fin_cases i
      · exact hlam0
      · exact hlam1
      · exact hlam2
    have hcl : ∀ l, lam 0 * g 0 l + lam 1 * g 1 l + lam 2 * g 2 l = 0 := by
      intro l; rw [l0, l1, l2]; linear_combination σ * hcomp l
    have c0 := hcl 0; have c1 := hcl 1; have c2 := hcl 2
    -- components along U, V, n
    have dU : ∀ i, dot U (g i) = ay i * n i := fun i => dotU_g U V (ax i) (ay i) i
    have dV : ∀ i, dot V (g i) = -ax i * n i := fun i => dotV_g U V (ax i) (ay i) i
    have dn : ∀ i, dot n (g i) = ax i * V i - ay i * U i := fun i => dotn_g hF (ax i) (ay i) i
    have e1 : lam 0 * ay 0 * n 0 + lam 1 * ay 1 * n 1 + lam 2 * ay 2 * n 2 = 0 := by
      have := dU 0; have := dU 1; have := dU 2
      have h : lam 0 * dot U (g 0) + lam 1 * dot U (g 1) + lam 2 * dot U (g 2) = 0 := by
        simp only [dot]; linear_combination U 0 * c0 + U 1 * c1 + U 2 * c2
      rw [dU 0, dU 1, dU 2] at h; linarith
    have e2 : lam 0 * ax 0 * n 0 + lam 1 * ax 1 * n 1 + lam 2 * ax 2 * n 2 = 0 := by
      have h : lam 0 * dot V (g 0) + lam 1 * dot V (g 1) + lam 2 * dot V (g 2) = 0 := by
        simp only [dot]; linear_combination V 0 * c0 + V 1 * c1 + V 2 * c2
      rw [dV 0, dV 1, dV 2] at h; linarith
    have e3 : lam 0 * (ax 0 * V 0 - ay 0 * U 0) + lam 1 * (ax 1 * V 1 - ay 1 * U 1)
        + lam 2 * (ax 2 * V 2 - ay 2 * U 2) = 0 := by
      have h : lam 0 * dot n (g 0) + lam 1 * dot n (g 1) + lam 2 * dot n (g 2) = 0 := by
        simp only [dot]; linear_combination n 0 * c0 + n 1 * c1 + n 2 * c2
      rw [dn 0, dn 1, dn 2] at h; linarith
    have hrows := S_rows hF lam ax ay e1 e2 e3
    set s11 := lam 0 * ax 0 * U 0 + lam 1 * ax 1 * U 1 + lam 2 * ax 2 * U 2
    set s12 := lam 0 * ax 0 * V 0 + lam 1 * ax 1 * V 1 + lam 2 * ax 2 * V 2
    set s22 := lam 0 * ay 0 * V 0 + lam 1 * ay 1 * V 1 + lam 2 * ay 2 * V 2
    have hSx : ∀ i, s11 * U i + s12 * V i = lam i * ax i := fun i => (hrows i).1
    have hSy : ∀ i, s12 * U i + s22 * V i = lam i * ay i := fun i => (hrows i).2
    -- S is positive definite
    have hval : ∀ i, dval U V i (K i) = ax i * U i + ay i * V i := fun i => rfl
    have htr : 0 < s11 + s22 := by
      have e : s11 + s22 = lam 0 * dval U V 0 (K 0) + lam 1 * dval U V 1 (K 1)
          + lam 2 * dval U V 2 (K 2) := by rw [hval, hval, hval]; ring
      rw [e]
      have := mul_pos hlam0 (hhpos 0); have := mul_pos hlam1 (hhpos 1)
      have := mul_pos hlam2 (hhpos 2)
      linarith
    have hdet : 0 < s11 * s22 - s12 ^ 2 := by
      have hid : (s11 * s22 - s12 ^ 2) * (U 0 * V 1 - V 0 * U 1)
          = (s11 * U 0 + s12 * V 0) * (s12 * U 1 + s22 * V 1)
            - (s12 * U 0 + s22 * V 0) * (s11 * U 1 + s12 * V 1) := by ring
      rw [hSx 0, hSy 0, hSx 1, hSy 1, hsin01] at hid
      have hdd := det_dirs (K 0) (K 1)
      set s01 := sin ((K 1 - K 0 : ℤ) * π / 5)
      have hid' : (s11 * s22 - s12 ^ 2) * (r 0 * r 1 * sin (φ 1 - φ 0)) = lam 0 * lam 1 * s01 := by
        rw [hid, ← hdd]; simp only [hax, hay]; ring
      have hs01 : s01 ≠ 0 := by intro h; rw [h, mul_zero] at hσ01; exact lt_irrefl _ hσ01
      have hpos : 0 < r 0 * r 1 * (sin (φ 1 - φ 0) * s01) :=
        mul_pos (mul_pos (hrpos 0) (hrpos 1)) g01.2
      have hrhs : 0 < lam 0 * lam 1 * s01 ^ 2 := by
        have := sq_pos_of_ne_zero hs01
        positivity
      by_contra hle
      push Not at hle
      have : (s11 * s22 - s12 ^ 2) * (r 0 * r 1 * (sin (φ 1 - φ 0) * s01)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hpos.le
      have e : (s11 * s22 - s12 ^ 2) * (r 0 * r 1 * (sin (φ 1 - φ 0) * s01))
          = lam 0 * lam 1 * s01 ^ 2 := by
        rw [show (s11 * s22 - s12 ^ 2) * (r 0 * r 1 * (sin (φ 1 - φ 0) * s01))
          = (s11 * s22 - s12 ^ 2) * (r 0 * r 1 * sin (φ 1 - φ 0)) * s01 by ring, hid']
        ring
      linarith
    obtain ⟨h11, h22, hd⟩ := psd_of_tr_det htr hdet
    have hm : ∀ i, U i * ax i + V i * ay i ≤ mval U V := by
      intro i; have := hhle i; rw [hval] at this; linarith
    have finish : ∀ f mm l : Fin 3, f ≠ mm → f ≠ l → mm ≠ l →
        K f % 10 = (K mm - 3) % 10 → K l % 10 = (K mm + 3) % 10 → tau ≤ mval U V := by
      intro f mm l hfm hfl hml h1 h2
      exact pattern_apply U V ax ay lam s11 s12 s22 (mval U V) f mm l hfm hfl hml hUU hVV hUV
        (cos_sq_add_sin_sq _) (shift_minus3 h1) (shift_plus3 h2) h11 h22 hd
        (fun i => (hlam i).le) (by linarith) hSx hSy hm
    have hpat : (K 0 % 10 = (K 1 - 3) % 10 ∧ K 2 % 10 = (K 1 + 3) % 10) ∨
        (K 2 % 10 = (K 1 - 3) % 10 ∧ K 0 % 10 = (K 1 + 3) % 10) ∨
        (K 2 % 10 = (K 0 - 3) % 10 ∧ K 1 % 10 = (K 0 + 3) % 10) ∨
        (K 1 % 10 = (K 0 - 3) % 10 ∧ K 2 % 10 = (K 0 + 3) % 10) ∨
        (K 1 % 10 = (K 2 - 3) % 10 ∧ K 0 % 10 = (K 2 + 3) % 10) ∨
        (K 0 % 10 = (K 2 - 3) % 10 ∧ K 1 % 10 = (K 2 + 3) % 10) :=
      gap_pattern (K 0) (K 1) (K 2) g01.1 g12.1 g20.1
    have : tau ≤ mval U V := by
      rcases hpat with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact finish 0 1 2 (by decide) (by decide) (by decide) a b
      · exact finish 2 1 0 (by decide) (by decide) (by decide) a b
      · exact finish 2 0 1 (by decide) (by decide) (by decide) a b
      · exact finish 1 0 2 (by decide) (by decide) (by decide) a b
      · exact finish 1 2 0 (by decide) (by decide) (by decide) a b
      · exact finish 0 2 1 (by decide) (by decide) (by decide) a b
    exact absurd this (not_le.2 hlt)

/-- **Every frame has a decagon coordinate at least `τ`.** -/
theorem width_ge {U V : Pt} (hF : IsFrame U V) : tau ≤ mval U V := by
  obtain ⟨U0, V0, hF0, hmin⟩ := exists_min_frame
  refine le_trans ?_ (hmin U V hF)
  by_contra hlt
  push Not at hlt
  have hn := fun i => row_small hF0 hlt i
  have hk := k0_bounds.1
  have hne : ∀ i, nrm U0 V0 i ≠ 0 := by
    intro i h; have := hn i; rw [h] at this; nlinarith
  let σ : Fin 3 → ℝ := fun i => if 0 < nrm U0 V0 i then 1 else -1
  have hσ1 : ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro i; simp only [σ]; split_ifs <;> simp
  have hσ2 : ∀ i, σ i ^ 2 = 1 := by
    intro i; rcases hσ1 i with h | h <;> rw [h] <;> norm_num
  have hσn : ∀ i, 0 < σ i * nrm U0 V0 i := by
    intro i; simp only [σ]
    split_ifs with h
    · linarith
    · push Not at h; have := lt_of_le_of_ne h (hne i); linarith
  have hF1 := flip_frame hσ2 hF0
  have hm1 : mval (flip σ U0) (flip σ V0) = mval U0 V0 := mval_flip hσ1 U0 V0
  obtain ⟨e0, e1, e2⟩ := nrm_flip σ U0 V0
  have s0 := hσ2 0; have s1 := hσ2 1; have s2 := hσ2 2
  have p0 := hσn 0; have p1 := hσn 1; have p2 := hσn 2
  refine width_core hF1 (fun U' V' h => hm1 ▸ hmin U' V' h) ?_ ?_ ?_ (hm1 ▸ hlt)
  · rw [e0, e1]
    have : σ 1 * σ 2 * nrm U0 V0 0 * (σ 0 * σ 2 * nrm U0 V0 1)
        = (σ 0 * nrm U0 V0 0) * (σ 1 * nrm U0 V0 1) * σ 2 ^ 2 := by ring
    rw [this, s2, mul_one]; exact mul_pos p0 p1
  · rw [e1, e2]
    have : σ 0 * σ 2 * nrm U0 V0 1 * (σ 0 * σ 1 * nrm U0 V0 2)
        = (σ 1 * nrm U0 V0 1) * (σ 2 * nrm U0 V0 2) * σ 0 ^ 2 := by ring
    rw [this, s0, mul_one]; exact mul_pos p1 p2
  · rw [e2, e0]
    have : σ 0 * σ 1 * nrm U0 V0 2 * (σ 1 * σ 2 * nrm U0 V0 0)
        = (σ 2 * nrm U0 V0 2) * (σ 0 * nrm U0 V0 0) * σ 1 ^ 2 := by ring
    rw [this, s1, mul_one]; exact mul_pos p2 p0

end Width

/-- **Lemma `lem:decagonwidth`** (paper line 2033), exactly as stated in `Statements.lean`. -/
theorem decagonWidth : Claim.decagonWidth := by
  intro u v hu hv huv
  have hF : Width.IsFrame u v := ⟨hu, hv, huv⟩
  obtain ⟨i, j, hj⟩ := Width.mval_attained u v
  have h := Width.width_ge hF
  rw [← hj, Width.dval_emod] at h
  have h0 : 0 ≤ j % 10 := Int.emod_nonneg j (by norm_num)
  have h1 : j % 10 < 10 := Int.emod_lt_of_pos j (by norm_num)
  have hval : ∀ (t : Fin 5), (cos ((t : ℝ) * π / 5) • u + sin ((t : ℝ) * π / 5) • v) i
      = Width.dval u v i ((t : ℕ) : ℤ) := by
    intro t; simp [Width.dval]
  by_cases h5 : j % 10 < 5
  · refine ⟨i, ⟨(j % 10).toNat, by omega⟩, ?_⟩
    rw [hval]
    have : (((⟨(j % 10).toNat, by omega⟩ : Fin 5) : ℕ) : ℤ) = j % 10 := by
      simp [Int.toNat_of_nonneg h0]
    rw [this]
    exact h.trans (le_abs_self _)
  · refine ⟨i, ⟨(j % 10 - 5).toNat, by omega⟩, ?_⟩
    rw [hval]
    have : (((⟨(j % 10 - 5).toNat, by omega⟩ : Fin 5) : ℕ) : ℤ) = j % 10 - 5 := by
      simp only [Int.toNat_of_nonneg (by omega : 0 ≤ j % 10 - 5)]
    rw [this]
    have e := Width.dval_add_five u v i (j % 10 - 5)
    rw [show j % 10 - 5 + 5 = j % 10 by ring] at e
    rw [e] at h
    exact h.trans (neg_le_abs _)

end NgonsOnCube
