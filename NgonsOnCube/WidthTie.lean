import NgonsOnCube.WidthFrame

/-!
# A tied coordinate maximum forces width at least `τ`

Paper lines 3219–3245 (paragraph "A tied coordinate maximum"). If coordinate `i` of the
decagon is maximized at two adjacent vertices, the row `pᵢ` is perpendicular to a decagon
direction `q_l`. We prove: whenever some decagon value `dval U V i l` vanishes, the frame has
`τ ≤ mval U V` (`tie_bound`).

In the coordinates `xⱼ = ⟨pⱼ, d_l⟩`, `yⱼ = ⟨pⱼ, d_l⊥⟩` the frame identities give
`x_a² + x_b² = 1`, `y_a² = (1 − yᵢ²) x_b²` and `y_b² = (1 − yᵢ²) x_a²`. The decagon values
include `|x_a|`, `C|x_a| + S|y_a|` and `c|yᵢ|`, and `tie_core` is the paper's monotonicity
argument on `[2a, π/4]` in algebraic form.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

/-- The concave estimate `C X + (√2 τ − C) Y ≥ τ` for `X ≥ Y ≥ 0`, `X² + Y² = 1`. -/
lemma concave_est {X Y : ℝ} (hY : 0 ≤ Y) (hXY : Y ≤ X) (h : X ^ 2 + Y ^ 2 = 1) :
    tau ≤ cos (π / 5) * X + (√2 * tau - cos (π / 5)) * Y := by
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨C1, C2⟩ := C_bounds
  obtain ⟨r1, r2⟩ := b2
  set C := cos (π / 5)
  set r := √2 / 2 with hr_def
  have hr2 : r ^ 2 = 1 / 2 := by rw [hr_def, div_pow, sq2]; norm_num
  have hr : 0.7071067 < r ∧ r < 0.7071068 := by constructor <;> (rw [hr_def]; linarith)
  have hX1 : X ≤ 1 := by nlinarith
  have hYr : Y ≤ r := by nlinarith
  have hXr : r ≤ X := by nlinarith
  set Q := √2 * tau - C
  have hQ : 0.3196 < Q ∧ Q < 0.3197 := by constructor <;> nlinarith
  have htau : tau = r * (C + Q) := by
    simp only [Q, hr_def]; have := sq2; linear_combination (-tau / 2) * this
  -- (X - r)(X + r) = (r - Y)(r + Y)
  have hfac : (X - r) * (X + r) = (r - Y) * (r + Y) := by nlinarith
  have hPQ : Q * (X + r) ≤ C * (r + Y) := by nlinarith
  have hmain : Q * (r - Y) ≤ C * (X - r) := by
    have h1 : (X + r) * (Q * (r - Y)) ≤ (X + r) * (C * (X - r)) := by
      have := mul_le_mul_of_nonneg_left hPQ (sub_nonneg.2 hYr)
      nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  rw [htau]; nlinarith

/-- Core inequality of the tied case. -/
lemma tie_core {X Y Z K m : ℝ} (hY : 0 ≤ Y) (hXY : Y ≤ X) (h : X ^ 2 + Y ^ 2 = 1)
    (hZ : 0 ≤ Z) (hZ2 : Z ^ 2 = K * Y ^ 2) (hK : k0 ^ 2 < K)
    (h1 : X ≤ m) (h3 : cos (π / 5) * X + sin (π / 5) * Z ≤ m) : tau ≤ m := by
  by_contra hm
  push Not at hm
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨k1, k2⟩ := k0_bounds
  obtain ⟨S1, S2⟩ := S_bounds
  have hXt : X < tau := lt_of_le_of_lt h1 hm
  have hYpos : 0 < Y := by nlinarith
  have hZk : k0 * Y < Z := by
    by_contra hz
    push Not at hz
    have : Z ^ 2 ≤ (k0 * Y) ^ 2 := pow_le_pow_left₀ hZ hz 2
    nlinarith [mul_pos hYpos hYpos]
  have hest := concave_est hY hXY h
  have hk := k0_mul
  have : sin (π / 5) * (k0 * Y) < sin (π / 5) * Z := mul_lt_mul_of_pos_left hZk (by linarith)
  nlinarith

/-- The algebraic form of the tied case. Here `xa, xb, ya, yb` are the coordinates of the two
other rows and `yi` that of the tied row. -/
lemma tie_alg {xa xb ya yb yi m : ℝ} (hx : xa ^ 2 + xb ^ 2 = 1)
    (hy : ya ^ 2 + yb ^ 2 + yi ^ 2 = 1) (hxy : xa * ya + xb * yb = 0)
    (ha : |xa| ≤ m) (hb : |xb| ≤ m)
    (ha' : cos (π / 5) * |xa| + sin (π / 5) * |ya| ≤ m)
    (hb' : cos (π / 5) * |xb| + sin (π / 5) * |yb| ≤ m)
    (hi : cos (π / 10) * |yi| ≤ m) : tau ≤ m := by
  by_contra hm
  push Not at hm
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨c1, c2⟩ := c_bounds
  have hw := w0_mul
  have hkw := k0_sq_add_w0_sq
  obtain ⟨w1, w2⟩ := w0_bounds
  have hyi : |yi| < w0 := by
    by_contra h; push Not at h
    have : cos (π / 10) * w0 ≤ cos (π / 10) * |yi| := mul_le_mul_of_nonneg_left h (by linarith)
    nlinarith
  have hyi2 : yi ^ 2 < w0 ^ 2 := by
    rw [← sq_abs yi]; exact pow_lt_pow_left₀ hyi (abs_nonneg _) (by norm_num)
  set K := 1 - yi ^ 2
  have hK : k0 ^ 2 < K := by simp only [K]; linarith
  have hya : ya ^ 2 = K * xb ^ 2 := by
    simp only [K]
    have : ya ^ 2 * (xa ^ 2 + xb ^ 2) = xb ^ 2 * (ya ^ 2 + yb ^ 2) := by
      have h2 : xa ^ 2 * ya ^ 2 = xb ^ 2 * yb ^ 2 := by
        have : xa * ya = -(xb * yb) := by linarith
        calc xa ^ 2 * ya ^ 2 = (xa * ya) ^ 2 := by ring
          _ = (xb * yb) ^ 2 := by rw [this]; ring
          _ = xb ^ 2 * yb ^ 2 := by ring
      linarith
    rw [hx] at this; nlinarith
  have hyb : yb ^ 2 = K * xa ^ 2 := by
    simp only [K]
    have : yb ^ 2 * (xa ^ 2 + xb ^ 2) = xa ^ 2 * (ya ^ 2 + yb ^ 2) := by
      have h2 : xa ^ 2 * ya ^ 2 = xb ^ 2 * yb ^ 2 := by
        have : xa * ya = -(xb * yb) := by linarith
        calc xa ^ 2 * ya ^ 2 = (xa * ya) ^ 2 := by ring
          _ = (xb * yb) ^ 2 := by rw [this]; ring
          _ = xb ^ 2 * yb ^ 2 := by ring
      linarith
    rw [hx] at this; nlinarith
  have hx' : |xa| ^ 2 + |xb| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hx
  rcases le_total |xb| |xa| with hab | hab
  · have := tie_core (abs_nonneg xb) hab hx' (abs_nonneg ya)
      (by rw [sq_abs, sq_abs]; exact hya) hK ha ha'
    linarith
  · have := tie_core (abs_nonneg xa) hab (by linarith) (abs_nonneg yb)
      (by rw [sq_abs, sq_abs]; exact hyb) hK hb hb'
    linarith

/-! ## Decagon values in a rotated basis -/

/-- `⟨pⱼ, d_l⊥⟩`, the component along the direction `90°` after `d_l`. -/
def yval (U V : Pt) (j : Fin 3) (l : ℤ) : ℝ :=
  -sin (l * π / 5) * U j + cos (l * π / 5) * V j

lemma dval_add (U V : Pt) (j : Fin 3) (l d : ℤ) :
    dval U V j (l + d) = cos (d * π / 5) * dval U V j l + sin (d * π / 5) * yval U V j l := by
  unfold dval yval
  have : ((l + d : ℤ) : ℝ) * π / 5 = (l : ℝ) * π / 5 + (d : ℝ) * π / 5 := by push_cast; ring
  rw [this, cos_add, sin_add]; ring

lemma cos_two_pi_div_five : cos (2 * π / 5) = sin (π / 10) := by
  rw [← cos_pi_div_two_sub]; congr 1; ring

lemma sin_two_pi_div_five : sin (2 * π / 5) = cos (π / 10) := by
  rw [← sin_pi_div_two_sub]; congr 1; ring

lemma trig_d (d : ℤ) :
    (d = 1 → cos (d * π / 5) = cos (π / 5) ∧ sin (d * π / 5) = sin (π / 5)) ∧
    (d = -1 → cos (d * π / 5) = cos (π / 5) ∧ sin (d * π / 5) = -sin (π / 5)) ∧
    (d = 2 → cos (d * π / 5) = sin (π / 10) ∧ sin (d * π / 5) = cos (π / 10)) ∧
    (d = 4 → cos (d * π / 5) = -cos (π / 5) ∧ sin (d * π / 5) = sin (π / 5)) ∧
    (d = 5 → cos (d * π / 5) = -1 ∧ sin (d * π / 5) = 0) ∧
    (d = 6 → cos (d * π / 5) = -cos (π / 5) ∧ sin (d * π / 5) = -sin (π / 5)) ∧
    (d = 7 → cos (d * π / 5) = -sin (π / 10) ∧ sin (d * π / 5) = -cos (π / 10)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> push_cast
  · constructor <;> congr 1 <;> ring
  · rw [show (-1 : ℝ) * π / 5 = -(π / 5) by ring, cos_neg, sin_neg]; exact ⟨rfl, rfl⟩
  · rw [show (2 : ℝ) * π / 5 = 2 * π / 5 by ring, cos_two_pi_div_five, sin_two_pi_div_five]
    exact ⟨rfl, rfl⟩
  · rw [show (4 : ℝ) * π / 5 = π - π / 5 by ring, cos_pi_sub, sin_pi_sub]; exact ⟨rfl, rfl⟩
  · rw [show (5 : ℝ) * π / 5 = π by ring, cos_pi, sin_pi]; exact ⟨rfl, rfl⟩
  · rw [show (6 : ℝ) * π / 5 = π / 5 + π by ring, cos_add_pi, sin_add_pi]; exact ⟨rfl, rfl⟩
  · rw [show (7 : ℝ) * π / 5 = 2 * π / 5 + π by ring, cos_add_pi, sin_add_pi,
      cos_two_pi_div_five, sin_two_pi_div_five]
    exact ⟨rfl, rfl⟩

lemma rot_sums {U V : Pt} (hF : IsFrame U V) (l : ℤ) :
    dval U V 0 l ^ 2 + dval U V 1 l ^ 2 + dval U V 2 l ^ 2 = 1 ∧
    yval U V 0 l ^ 2 + yval U V 1 l ^ 2 + yval U V 2 l ^ 2 = 1 ∧
    dval U V 0 l * yval U V 0 l + dval U V 1 l * yval U V 1 l
      + dval U V 2 l * yval U V 2 l = 0 := by
  obtain ⟨hUU, hVV, hUV⟩ := hF.sums
  have hcs := sin_sq_add_cos_sq ((l : ℝ) * π / 5)
  unfold dval yval
  set a := cos ((l : ℝ) * π / 5)
  set b := sin ((l : ℝ) * π / 5)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a ^ 2 * hUU + b ^ 2 * hVV + 2 * a * b * hUV + hcs
  · linear_combination b ^ 2 * hUU + a ^ 2 * hVV - 2 * a * b * hUV + hcs
  · linear_combination (-a * b) * hUU + a * b * hVV + (a ^ 2 - b ^ 2) * hUV

/-- Bounds read off from the decagon values around direction `l`. -/
lemma vals_around {U V : Pt} (j : Fin 3) (l : ℤ) :
    |dval U V j l| ≤ mval U V ∧
    cos (π / 5) * |dval U V j l| + sin (π / 5) * |yval U V j l| ≤ mval U V ∧
    (dval U V j l = 0 → cos (π / 10) * |yval U V j l| ≤ mval U V) := by
  have d1 := (trig_d 1).1 rfl
  have dm1 := (trig_d (-1)).2.1 rfl
  have d2 := (trig_d 2).2.2.1 rfl
  have d4 := (trig_d 4).2.2.2.1 rfl
  have d5 := (trig_d 5).2.2.2.2.1 rfl
  have d6 := (trig_d 6).2.2.2.2.2.1 rfl
  have d7 := (trig_d 7).2.2.2.2.2.2 rfl
  have v1 := le_mval U V j (l + 1); rw [dval_add, d1.1, d1.2] at v1
  have vm1 := le_mval U V j (l + -1); rw [dval_add, dm1.1, dm1.2] at vm1
  have v4 := le_mval U V j (l + 4); rw [dval_add, d4.1, d4.2] at v4
  have v6 := le_mval U V j (l + 6); rw [dval_add, d6.1, d6.2] at v6
  have v5 := le_mval U V j (l + 5); rw [dval_add, d5.1, d5.2] at v5
  have v2 := le_mval U V j (l + 2); rw [dval_add, d2.1, d2.2] at v2
  have v7 := le_mval U V j (l + 7); rw [dval_add, d7.1, d7.2] at v7
  have v0 := le_mval U V j l
  have hC : 0 < cos (π / 5) := by obtain ⟨h, _⟩ := C_bounds; linarith
  have hS : 0 < sin (π / 5) := sin_pi_div_five_pos
  set x := dval U V j l
  set y := yval U V j l
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le']; constructor <;> linarith
  · rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩ <;>
      rw [hx, hy] <;> linarith
  · intro h0
    rw [h0] at v2 v7
    rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩ <;> rw [hy] <;> linarith

/-- **Tied case.** If a decagon value vanishes, then `τ ≤ mval`. -/
theorem tie_bound {U V : Pt} (hF : IsFrame U V) (i : Fin 3) (l : ℤ)
    (h0 : dval U V i l = 0) : tau ≤ mval U V := by
  obtain ⟨hx, hy, hxy⟩ := rot_sums hF l
  have A := fun j => vals_around (U := U) (V := V) j l
  have hi := (A i).2.2 h0
  fin_cases i
  · simp only [Fin.zero_eta] at h0 hi
    rw [h0] at hx hxy
    exact tie_alg (by linarith) (by linarith) (by linarith) (A 1).1 (A 2).1 (A 1).2.1 (A 2).2.1 hi
  · simp only [Fin.mk_one] at h0 hi
    rw [h0] at hx hxy
    exact tie_alg (by linarith) (by linarith) (by linarith) (A 0).1 (A 2).1 (A 0).2.1 (A 2).2.1 hi
  · simp only [Fin.reduceFinMk] at h0 hi
    rw [h0] at hx hxy
    exact tie_alg (by linarith) (by linarith) (by linarith) (A 0).1 (A 1).1 (A 0).2.1 (A 1).2.1 hi

end Width
end NgonsOnCube
