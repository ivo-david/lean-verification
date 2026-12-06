import NgonsOnCube.SinPoly

/-!
# The heptagons of cases I and II (Sec. 7, appendix `app:heptagons`)

With `α = π/7`, `c = cos α`, `b = cos 3α` and `d = 1/(1+c)`, the paper's coordinate
functions on the unit heptagon `pⱼ = (sin((2j−1)α), −cos((2j−1)α))` (lines 2975–3053) are,
written as functions of the vertex index `j`:

* **Case I** (four occupied faces, lines 2994–3023), with `λ = 1/((1+c)√(2c))`:
  `x = λ(c − cos(2π(j − 5/2)/7))`, `y = λ(c − cos(2π(j − 11/2)/7))`,
  `z = d(c − cos(2π(j − 1/2)/7))`, i.e. `λ(c − a u − b v)`, `λ(c + a u − b v)` and
  `d(v + c)`. Side `√(2/cos(π/7) − 2)`.
* **Case II** (five occupied faces, lines 3025–3067):
  `x = d(c − cos(2π(j − 5/2)/7))`, `y = d√(2b)(1 − cos(2π(j − 5)/7))`, `z` as in case I.
  Side `2 sin(π/7)√(1 + cos(3π/7))/(1 + cos(π/7))`.

Both are `sinPoly`s. The tight-frame conditions reduce to product-to-sum identities, and
the bounds follow from the sample bounds in `SinPoly.lean`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Constants -/

/-- `c = cos(π/7)`. -/
def c7 : ℝ := cos (π / 7)
/-- `b = cos(3π/7)`. -/
def b7 : ℝ := cos (3 * π / 7)
/-- `d = 1/(1 + c)`. -/
def hd : ℝ := 1 / (1 + c7)
/-- `λ = 1/((1 + c)√(2c))`. -/
def hlam : ℝ := 1 / ((1 + c7) * √(2 * c7))

lemma c7_gt_half : 1 / 2 < c7 := by
  unfold c7; rw [← cos_pi_div_three]
  apply cos_lt_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]

lemma c7_lt_one : c7 < 1 := by
  unfold c7; rw [← cos_zero]
  apply cos_lt_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]

lemma b7_pos : 0 < b7 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma b7_lt_half : b7 < 1 / 2 := by
  unfold b7; rw [← cos_pi_div_three]
  apply cos_lt_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]

lemma hd_pos : 0 < hd := by have := c7_gt_half; unfold hd; positivity
lemma hlam_pos : 0 < hlam := by
  have := c7_gt_half; unfold hlam; have : 0 < √(2 * c7) := Real.sqrt_pos.2 (by linarith)
  positivity

lemma hd_mul : hd * (1 + c7) = 1 := by have := c7_gt_half; unfold hd; field_simp

lemma sqrt2c7_sq : √(2 * c7) ^ 2 = 2 * c7 := Real.sq_sqrt (by linarith [c7_gt_half])

lemma hlam_sq : hlam ^ 2 = hd ^ 2 / (2 * c7) := by
  have := c7_gt_half
  unfold hlam hd; rw [div_pow, mul_pow, sqrt2c7_sq]; field_simp

/-- `λ(1 + c) = 1/√(2c) ≤ 1`. -/
lemma hlam_mul_le : hlam * (1 + c7) ≤ 1 := by
  have h := c7_gt_half
  have hs : 1 ≤ √(2 * c7) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  unfold hlam; rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  nlinarith

/-! ### Product-to-sum identities at `π/7` -/

lemma two_cos_mul_cos (x y : ℝ) : 2 * cos x * cos y = cos (x + y) + cos (x - y) := by
  rw [cos_add, cos_sub]; ring

lemma two_cos_mul_sin (x y : ℝ) : 2 * cos x * sin y = sin (x + y) - sin (x - y) := by
  rw [sin_add, sin_sub]; ring

lemma hept_frame_I : TightFrame 7 ![hlam, hlam, hd] ![5 / 2, 11 / 2, 1 / 2] := by
  have hc := c7_gt_half
  have hl2 : hlam ^ 2 * (2 * c7) = hd ^ 2 := by
    rw [hlam_sq]; field_simp
  unfold c7 at hl2
  unfold TightFrame
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num,
    show 4 * π * (5 / 2) / 7 = 3 * π / 7 + π by ring,
    show 4 * π * (11 / 2) / 7 = π / 7 + π + 2 * π by ring,
    show 4 * π * (1 / 2) / 7 = 2 * π / 7 by ring, cos_add_two_pi, sin_add_two_pi,
    cos_add_pi, cos_add_pi, sin_add_pi, sin_add_pi]
  have e1 := two_cos_mul_cos (π / 7) (2 * π / 7)
  have e2 := two_cos_mul_sin (π / 7) (2 * π / 7)
  rw [show π / 7 + 2 * π / 7 = 3 * π / 7 by ring, show π / 7 - 2 * π / 7 = -(π / 7) by ring,
    cos_neg] at e1
  rw [show π / 7 + 2 * π / 7 = 3 * π / 7 by ring, show π / 7 - 2 * π / 7 = -(π / 7) by ring,
    sin_neg] at e2
  constructor
  · linear_combination hlam ^ 2 * e1 - cos (2 * π / 7) * hl2
  · linear_combination hlam ^ 2 * e2 - sin (2 * π / 7) * hl2

lemma hept_frame_II :
    TightFrame 7 ![hd, hd * √(2 * b7), hd] ![5 / 2, 5, 1 / 2] := by
  have hb : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith [b7_pos])
  unfold TightFrame
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num, mul_pow, hb,
    show 4 * π * (5 / 2) / 7 = 3 * π / 7 + π by ring,
    show 4 * π * 5 / 7 = (π - π / 7) + 2 * π by ring,
    show 4 * π * (1 / 2) / 7 = 2 * π / 7 by ring, cos_add_two_pi, sin_add_two_pi,
    cos_add_pi, sin_add_pi, cos_pi_sub, sin_pi_sub]
  have e1 := two_cos_mul_cos (3 * π / 7) (π / 7)
  have e2 := two_cos_mul_sin (3 * π / 7) (π / 7)
  rw [show 3 * π / 7 + π / 7 = π - 3 * π / 7 by ring, show 3 * π / 7 - π / 7 = 2 * π / 7 by ring,
    cos_pi_sub] at e1
  rw [show 3 * π / 7 + π / 7 = π - 3 * π / 7 by ring, show 3 * π / 7 - π / 7 = 2 * π / 7 by ring,
    sin_pi_sub] at e2
  unfold b7
  constructor
  · linear_combination (-hd ^ 2) * e1
  · linear_combination hd ^ 2 * e2

/-! ### Sample values -/

lemma samp_half {j : ℤ} {w : ℝ} (h : (j : ℝ) - w = 1 / 2 ∨ (j : ℝ) - w = -(1 / 2)) :
    cos (2 * π * ((j : ℝ) - w) / 7) = c7 := by
  unfold c7
  rcases h with h | h <;> rw [h]
  · ring_nf
  · rw [show 2 * π * -(1 / 2) / 7 = -(π / 7) by ring, cos_neg]

lemma samp_pi {j : ℤ} {w : ℝ} (h : (j : ℝ) - w = 7 / 2 ∨ (j : ℝ) - w = -(7 / 2)) :
    cos (2 * π * ((j : ℝ) - w) / 7) = -1 := by
  rcases h with h | h <;> rw [h]
  · rw [show 2 * π * (7 / 2) / 7 = π by ring, cos_pi]
  · rw [show 2 * π * -(7 / 2) / 7 = -π by ring, cos_neg, cos_pi]

lemma samp_lo {j : ℤ} {w : ℝ} {k : ℤ} (hw : w = k + 1 / 2) :
    cos (2 * π * ((j : ℝ) - w) / 7) ≤ c7 := by
  have := cos_sample_le_half (n := 7) (by norm_num) j hw
  unfold c7; simpa using this

lemma samp_int_lo {j : ℤ} {w : ℝ} {k : ℤ} (hw : w = k) :
    -c7 ≤ cos (2 * π * ((j : ℝ) - w) / 7) := by
  have := cos_sample_ge_int_odd (n := 7) 3 (by norm_num) j hw
  unfold c7; simpa using this

lemma hept_cases {j : ℤ} (h0 : 0 ≤ j) (h7 : j < 7) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega

/-! ### Case I -/

/-- Circumradius `R² = 1/(2c(1+c))` (line 3009). -/
def hR1 : ℝ := √(hlam ^ 2 + hd ^ 2 / 2)

lemma hR1_sq : hR1 ^ 2 = (hlam ^ 2 + hlam ^ 2 + hd ^ 2) / 2 := by
  unfold hR1; rw [Real.sq_sqrt (by positivity)]; ring

lemma hR1_pos : 0 < hR1 := Real.sqrt_pos.2 (by have := hd_pos; positivity)

/-- The four-face heptagon. -/
def hept4Poly : RegPoly 7 :=
  sinPoly 7 ![hlam, hlam, hd] ![5 / 2, 11 / 2, 1 / 2] ![hlam * c7, hlam * c7, hd * c7] hR1
    hR1_pos (by simpa using hR1_sq) hept_frame_I

lemma hept4_vertex (j : ℤ) :
    hept4Poly.vertex j 0 = hlam * c7 - hlam * cos (2 * π * ((j : ℝ) - 5 / 2) / 7) ∧
    hept4Poly.vertex j 1 = hlam * c7 - hlam * cos (2 * π * ((j : ℝ) - 11 / 2) / 7) ∧
    hept4Poly.vertex j 2 = hd * c7 - hd * cos (2 * π * ((j : ℝ) - 1 / 2) / 7) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hept4Poly, sinPoly_vertex (by norm_num)] <;> simp

lemma hept4Poly_inscribed : Inscribed hept4Poly := by
  have hl := hlam_pos
  have hd0 := hd_pos
  have hlm := hlam_mul_le
  have hdm := hd_mul
  have hc := c7_gt_half
  apply inscribed_of' (by norm_num)
  · intro j _ _ i
    obtain ⟨vx, vy, vz⟩ := hept4_vertex j
    have lx := samp_lo (j := j) (w := 5 / 2) (k := 2) (by norm_num)
    have ly := samp_lo (j := j) (w := 11 / 2) (k := 5) (by norm_num)
    have lz := samp_lo (j := j) (w := 1 / 2) (k := 0) (by norm_num)
    have ux := neg_one_le_cos (2 * π * ((j : ℝ) - 5 / 2) / 7)
    have uy := neg_one_le_cos (2 * π * ((j : ℝ) - 11 / 2) / 7)
    have uz := neg_one_le_cos (2 * π * ((j : ℝ) - 1 / 2) / 7)
    fin_cases i
    · simp only [Fin.zero_eta, vx]; constructor <;> nlinarith
    · simp only [Fin.mk_one, vy]; constructor <;> nlinarith
    · simp only [Fin.reduceFinMk, vz]; constructor <;> nlinarith
  · intro j h0 h7
    obtain ⟨vx, vy, vz⟩ := hept4_vertex j
    rcases hept_cases h0 h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl (by rw [vz, samp_half (by norm_num)]; ring)⟩
    · exact ⟨2, Or.inl (by rw [vz, samp_half (by norm_num)]; ring)⟩
    · exact ⟨0, Or.inl (by rw [vx, samp_half (by norm_num)]; ring)⟩
    · exact ⟨0, Or.inl (by rw [vx, samp_half (by norm_num)]; ring)⟩
    · exact ⟨2, Or.inr (by rw [vz, samp_pi (by norm_num)]; linarith)⟩
    · exact ⟨1, Or.inl (by rw [vy, samp_half (by norm_num)]; ring)⟩
    · exact ⟨1, Or.inl (by rw [vy, samp_half (by norm_num)]; ring)⟩
  · intro i v hv
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rcases hv with rfl | rfl
    · exact ⟨6, by rw [(hept4_vertex 6).1, samp_pi (by norm_num)]; nlinarith⟩
    · exact ⟨2, by rw [(hept4_vertex 2).1, samp_half (by norm_num)]; norm_num⟩
    · exact ⟨2, by rw [(hept4_vertex 2).2.1, samp_pi (by norm_num)]; nlinarith⟩
    · exact ⟨5, by rw [(hept4_vertex 5).2.1, samp_half (by norm_num)]; norm_num⟩
    · exact ⟨4, by rw [(hept4_vertex 4).2.2, samp_pi (by norm_num)]; linarith⟩
    · exact ⟨0, by rw [(hept4_vertex 0).2.2, samp_half (by norm_num)]; norm_num⟩

lemma hept4Poly_side : hept4Poly.side = sHept4 := by
  have hc := c7_gt_half
  have hc1 := c7_lt_one
  have hs : 0 < sin (π / 7) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hpos : 0 ≤ hept4Poly.side := (side_pos (by norm_num) hept4Poly).le
  have hq : 0 ≤ 2 / cos (π / 7) - 2 := by
    unfold c7 at hc hc1; rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  refine (pow_left_inj₀ hpos (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [Real.sq_sqrt hq]
  simp only [RegPoly.side, hept4Poly, sinPoly_R]
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num, mul_pow, mul_pow, hR1_sq, hlam_sq, sin_sq]
  unfold hd c7
  unfold c7 at hc
  field_simp
  ring

/-! ### Case II -/

/-- Circumradius `R² = d²(1 + b)` (line 3039). -/
def hR2 : ℝ := hd * √(1 + b7)

lemma hR2_pos : 0 < hR2 := by
  have := hd_pos; have : 0 < √(1 + b7) := Real.sqrt_pos.2 (by linarith [b7_pos])
  unfold hR2; positivity

lemma hR2_sq : hR2 ^ 2 = (hd ^ 2 + (hd * √(2 * b7)) ^ 2 + hd ^ 2) / 2 := by
  have hb : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith [b7_pos])
  unfold hR2; rw [mul_pow, mul_pow, hb, Real.sq_sqrt (by linarith [b7_pos])]; ring

/-- The five-face heptagon. -/
def hept5Poly : RegPoly 7 :=
  sinPoly 7 ![hd, hd * √(2 * b7), hd] ![5 / 2, 5, 1 / 2] ![hd * c7, hd * √(2 * b7), hd * c7] hR2
    hR2_pos (by simpa using hR2_sq) hept_frame_II

lemma hept5_vertex (j : ℤ) :
    hept5Poly.vertex j 0 = hd * c7 - hd * cos (2 * π * ((j : ℝ) - 5 / 2) / 7) ∧
    hept5Poly.vertex j 1 = hd * √(2 * b7) - hd * √(2 * b7) * cos (2 * π * ((j : ℝ) - 5) / 7) ∧
    hept5Poly.vertex j 2 = hd * c7 - hd * cos (2 * π * ((j : ℝ) - 1 / 2) / 7) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hept5Poly, sinPoly_vertex (by norm_num)] <;> simp

/-- `y ≤ √(2b) < 1` (line 3049). -/
lemma hept5_ymax : hd * √(2 * b7) * (1 + c7) < 1 := by
  have h2 : √(2 * b7) < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith [b7_pos]) (by linarith [b7_lt_half])
  have := hd_mul
  nlinarith [Real.sqrt_nonneg (2 * b7)]

lemma hept5Poly_inscribed : Inscribed hept5Poly := by
  have hd0 := hd_pos
  have hdm := hd_mul
  have hc := c7_gt_half
  have hy := hept5_ymax
  have hM : 0 < hd * √(2 * b7) := by
    have : 0 < √(2 * b7) := Real.sqrt_pos.2 (by linarith [b7_pos]); positivity
  apply inscribed_of' (by norm_num)
  · intro j _ _ i
    obtain ⟨vx, vy, vz⟩ := hept5_vertex j
    have lx := samp_lo (j := j) (w := 5 / 2) (k := 2) (by norm_num)
    have lz := samp_lo (j := j) (w := 1 / 2) (k := 0) (by norm_num)
    have ly := samp_int_lo (j := j) (w := 5) (k := 5) (by norm_num)
    have ux := neg_one_le_cos (2 * π * ((j : ℝ) - 5 / 2) / 7)
    have uz := neg_one_le_cos (2 * π * ((j : ℝ) - 1 / 2) / 7)
    have uy := cos_le_one (2 * π * ((j : ℝ) - 5) / 7)
    fin_cases i
    · simp only [Fin.zero_eta, vx]; constructor <;> nlinarith
    · simp only [Fin.mk_one, vy]; constructor <;> nlinarith
    · simp only [Fin.reduceFinMk, vz]; constructor <;> nlinarith
  · intro j h0 h7
    obtain ⟨vx, vy, vz⟩ := hept5_vertex j
    rcases hept_cases h0 h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl (by rw [vz, samp_half (by norm_num)]; ring)⟩
    · exact ⟨2, Or.inl (by rw [vz, samp_half (by norm_num)]; ring)⟩
    · exact ⟨0, Or.inl (by rw [vx, samp_half (by norm_num)]; ring)⟩
    · exact ⟨0, Or.inl (by rw [vx, samp_half (by norm_num)]; ring)⟩
    · exact ⟨2, Or.inr (by rw [vz, samp_pi (by norm_num)]; linarith)⟩
    · exact ⟨1, Or.inl (by rw [vy]; norm_num)⟩
    · exact ⟨0, Or.inr (by rw [vx, samp_pi (by norm_num)]; linarith)⟩
  · intro i v hv
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rcases hv with rfl | rfl
    · exact ⟨6, by rw [(hept5_vertex 6).1, samp_pi (by norm_num)]; linarith⟩
    · exact ⟨2, by rw [(hept5_vertex 2).1, samp_half (by norm_num)]; norm_num⟩
    · refine ⟨1, ?_⟩
      rw [(hept5_vertex 1).2.1, show 2 * π * (((1 : ℤ) : ℝ) - 5) / 7 = -(π / 7 + π) by
        push_cast; ring, cos_neg, cos_add_pi]
      unfold c7 at hc; nlinarith
    · exact ⟨5, by rw [(hept5_vertex 5).2.1]; norm_num⟩
    · exact ⟨4, by rw [(hept5_vertex 4).2.2, samp_pi (by norm_num)]; linarith⟩
    · exact ⟨0, by rw [(hept5_vertex 0).2.2, samp_half (by norm_num)]; norm_num⟩

lemma hept5Poly_side : hept5Poly.side = sHept5 := by
  simp only [RegPoly.side, hept5Poly, sinPoly_R, hR2, hd, sHept5, b7, c7]
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num]
  have : 0 < 1 + cos (π / 7) := by have := c7_gt_half; unfold c7 at this; linarith
  field_simp

theorem hept4_mem : sHept4 ∈ SideLengths 7 := ⟨hept4Poly, hept4Poly_inscribed, hept4Poly_side⟩
theorem hept5_mem : sHept5 ∈ SideLengths 7 := ⟨hept5Poly, hept5Poly_inscribed, hept5Poly_side⟩

end NgonsOnCube
