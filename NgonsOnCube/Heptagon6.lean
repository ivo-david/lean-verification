import NgonsOnCube.Heptagon
import NgonsOnCube.Frame
import NgonsOnCube.Dodecagon

/-!
# The six-face heptagon (Sec. 9, appendix `app:heptagons`, case III)

The paper's coordinates (lines 3111–3118) on the unit heptagon
`pⱼ = (uⱼ, vⱼ) = (sin((2j−1)α), −cos((2j−1)α))`, `α = π/7`, are
`x = H sin 2α + w cos 2α + H u − w v`, `y = H sin 3α + w cos 3α + H u + w v`,
`z = d(v + c)`. Here `H` is the root `b` of the theorem `thm:heptagon-classification`
(`heptRoot`) and `w` (the paper's `v`) is fixed by `SH + Tw = 1`.

* `heptRoot_quadratic`: `H` solves `(1+c) cos 2α H² − 2c cos(α/2) H + (2−c)/2 = 0`
  (line 3126).
* `hept6_HW`: then `H² − w² = d²/2` (system `eq:app-six-heptagon-system`).
* `hept6Poly_inscribed`: the contacts `x(p₂) = 1`, `x(p₅) = 0`, `y(p₃) = 1`, `y(p₆) = 0`,
  `z(p₀) = z(p₁) = 0`, `z(p₄) = 1` hold, and all coordinates lie in `[0, 1]`. The paper
  derives these from the supporting-line conditions (line 3089). Here they are checked
  with interval bounds, obtained from the cubic `8c³ − 4c² − 4c + 1 = 0` for `c = cos(π/7)`.
* `hept6_mem`: the side `2√2 H sin α` occurs.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ### Trigonometric values at multiples of `π/7` -/

/-- `s = sin(π/7)`. -/
def s7 : ℝ := sin (π / 7)
/-- `κ = cos(π/14)`. -/
def k14 : ℝ := cos (π / 14)

lemma c7_pos : 0 < c7 := by linarith [c7_gt_half]
lemma s7_pos : 0 < s7 := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
lemma k14_pos : 0 < k14 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma s7_sq : s7 ^ 2 = 1 - c7 ^ 2 := by unfold s7 c7; rw [sin_sq]
lemma k14_sq : k14 ^ 2 = (1 + c7) / 2 := by
  unfold k14 c7; rw [cos_sq, show 2 * (π / 14) = π / 7 by ring]; ring

lemma sin2_7 : sin (2 * π / 7) = 2 * s7 * c7 := by
  unfold s7 c7; rw [show 2 * π / 7 = 2 * (π / 7) by ring, sin_two_mul]
lemma cos2_7 : cos (2 * π / 7) = 2 * c7 ^ 2 - 1 := by
  unfold c7; rw [show 2 * π / 7 = 2 * (π / 7) by ring, cos_two_mul]
lemma sin3_7 : sin (3 * π / 7) = s7 * (4 * c7 ^ 2 - 1) := by
  unfold s7 c7; rw [show 3 * π / 7 = 3 * (π / 7) by ring, sin_three_mul]
  have := sin_sq_add_cos_sq (π / 7); linear_combination (-4 * sin (π / 7)) * this
lemma cos3_7 : cos (3 * π / 7) = 4 * c7 ^ 3 - 3 * c7 := by
  unfold c7; rw [show 3 * π / 7 = 3 * (π / 7) by ring, cos_three_mul]

/-- `cos(π/7)` is a root of `8c³ − 4c² − 4c + 1`. -/
lemma c7_cubic : 8 * c7 ^ 3 - 4 * c7 ^ 2 - 4 * c7 + 1 = 0 := by
  have h : cos (3 * π / 7) = -cos (4 * π / 7) := by
    rw [show 4 * π / 7 = π - 3 * π / 7 by ring, cos_pi_sub, neg_neg]
  have h4 : cos (4 * π / 7) = 2 * (2 * c7 ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * π / 7 = 2 * (2 * π / 7) by ring, cos_two_mul, cos2_7]
  rw [cos3_7, h4] at h
  have hc := c7_pos
  have : (c7 + 1) * (8 * c7 ^ 3 - 4 * c7 ^ 2 - 4 * c7 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact h1

lemma c7_bounds : 0.9009 < c7 ∧ c7 < 0.9011 := by
  have h := c7_cubic
  have h1 := c7_gt_half
  have h2 := c7_lt_one
  constructor
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h1.le)) (sub_nonneg.2 h1.le)]
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h2.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h2.le)) (sub_nonneg.2 h2.le)]

lemma s7_bounds : 0.4336 < s7 ∧ s7 < 0.4341 := by
  obtain ⟨c1, c2⟩ := c7_bounds; have := s7_sq; have := s7_pos
  constructor <;> nlinarith

lemma k14_bounds : 0.9749 < k14 ∧ k14 < 0.9750 := by
  obtain ⟨c1, c2⟩ := c7_bounds; have := k14_sq; have := k14_pos
  constructor <;> nlinarith

/-- `S = sin 2α + sin 3α = 2 c κ` (sum to product, `sin(5π/14) = cos(π/7)`). -/
lemma hS_eq : sin (2 * π / 7) + sin (3 * π / 7) = 2 * c7 * k14 := by
  have e1 : 2 * π / 7 = 5 * π / 14 - π / 14 := by ring
  have e2 : 3 * π / 7 = 5 * π / 14 + π / 14 := by ring
  have e3 : sin (5 * π / 14) = c7 := by
    unfold c7; rw [show 5 * π / 14 = π / 2 - π / 7 by ring, sin_pi_div_two_sub]
  rw [e1, e2, sin_sub, sin_add, e3]; unfold k14; ring

/-- `T = cos 2α + cos 3α = 2 s κ`. -/
lemma hT_eq : cos (2 * π / 7) + cos (3 * π / 7) = 2 * s7 * k14 := by
  have e1 : 2 * π / 7 = 5 * π / 14 - π / 14 := by ring
  have e2 : 3 * π / 7 = 5 * π / 14 + π / 14 := by ring
  have e3 : cos (5 * π / 14) = s7 := by
    unfold s7; rw [show 5 * π / 14 = π / 2 - π / 7 by ring, cos_pi_div_two_sub]
  rw [e1, e2, cos_sub, cos_add, e3]; unfold k14; ring

/-! ### The root `H` and the parameter `w` -/

/-- The discriminant `c²κ² − ½(1+c) cos 2α (2−c)`. -/
def hD : ℝ := c7 ^ 2 * k14 ^ 2 - 1 / 2 * (1 + c7) * cos (2 * π / 7) * (2 - c7)

lemma hD_eq : hD = (1 + c7) / 2 * (2 * c7 ^ 3 - 3 * c7 ^ 2 - c7 + 2) := by
  unfold hD; rw [k14_sq, cos2_7]; ring

lemma hD_bounds : 0.12 < hD ∧ hD < 0.1204 := by
  obtain ⟨c1, c2⟩ := c7_bounds
  rw [hD_eq]; constructor <;> nlinarith [mul_pos (by linarith : (0 : ℝ) < c7 - 0.9009)
    (by linarith : (0 : ℝ) < 0.9011 - c7)]

lemma sqrt_hD_bounds : 0.3464 < √hD ∧ √hD < 0.347 := by
  obtain ⟨d1, d2⟩ := hD_bounds
  have h := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ hD)
  have h0 := Real.sqrt_nonneg hD
  constructor <;> nlinarith

lemma heptRoot_eq : heptRoot = (c7 * k14 - √hD) / ((1 + c7) * cos (2 * π / 7)) := by
  unfold heptRoot hD c7 k14; ring_nf

lemma hA7_pos : 0 < (1 + c7) * cos (2 * π / 7) := by
  rw [cos2_7]; obtain ⟨c1, c2⟩ := c7_bounds; nlinarith

/-- **The quadratic for `H`** (line 3126). -/
lemma heptRoot_quadratic :
    (1 + c7) * cos (2 * π / 7) * heptRoot ^ 2 - 2 * c7 * k14 * heptRoot + (2 - c7) / 2 = 0 := by
  have hA := hA7_pos
  have hsq : √hD ^ 2 = c7 ^ 2 * k14 ^ 2 - 1 / 2 * (1 + c7) * cos (2 * π / 7) * (2 - c7) :=
    Real.sq_sqrt (by linarith [hD_bounds.1])
  have hH : heptRoot * ((1 + c7) * cos (2 * π / 7)) = c7 * k14 - √hD := by
    rw [heptRoot_eq, div_mul_cancel₀ _ hA.ne']
  have key : ((1 + c7) * cos (2 * π / 7)) * ((1 + c7) * cos (2 * π / 7) * heptRoot ^ 2
      - 2 * c7 * k14 * heptRoot + (2 - c7) / 2) = 0 := by
    have e : ((1 + c7) * cos (2 * π / 7)) * ((1 + c7) * cos (2 * π / 7) * heptRoot ^ 2
        - 2 * c7 * k14 * heptRoot + (2 - c7) / 2)
        = (heptRoot * ((1 + c7) * cos (2 * π / 7))) ^ 2
          - 2 * c7 * k14 * (heptRoot * ((1 + c7) * cos (2 * π / 7)))
          + (1 + c7) * cos (2 * π / 7) * ((2 - c7) / 2) := by ring
    rw [e, hH]; linear_combination hsq
  exact (mul_eq_zero.1 key).resolve_left hA.ne'

lemma ck_bounds : 0.8782 < c7 * k14 ∧ c7 * k14 < 0.8786 := by
  obtain ⟨c1, c2⟩ := c7_bounds; obtain ⟨k1, k2⟩ := k14_bounds
  constructor <;> nlinarith

lemma sk_bounds : 0.4227 < s7 * k14 ∧ s7 * k14 < 0.4233 := by
  obtain ⟨c1, c2⟩ := s7_bounds; obtain ⟨k1, k2⟩ := k14_bounds
  constructor <;> nlinarith

lemma hA7_bounds : 1.1846 < (1 + c7) * cos (2 * π / 7) ∧ (1 + c7) * cos (2 * π / 7) < 1.1864 := by
  rw [cos2_7]; obtain ⟨c1, c2⟩ := c7_bounds
  constructor <;> nlinarith [mul_pos (by linarith : (0 : ℝ) < c7 - 0.9009)
    (by linarith : (0 : ℝ) < 0.9011 - c7)]

lemma heptRoot_bounds : 0.4475 < heptRoot ∧ heptRoot < 0.4495 := by
  have hA := hA7_pos
  obtain ⟨a1, a2⟩ := hA7_bounds
  obtain ⟨p1, p2⟩ := ck_bounds
  obtain ⟨r1, r2⟩ := sqrt_hD_bounds
  rw [heptRoot_eq, lt_div_iff₀ hA, div_lt_iff₀ hA]
  constructor <;> nlinarith

/-- The paper's `v` (renamed `w` here), from `SH + Tw = 1`. -/
def hW : ℝ := (1 - 2 * c7 * k14 * heptRoot) / (2 * s7 * k14)

lemma hT_pos : 0 < 2 * s7 * k14 := by have := s7_pos; have := k14_pos; positivity

lemma hW_bounds : 0.248 < hW ∧ hW < 0.2535 := by
  obtain ⟨p1, p2⟩ := ck_bounds
  obtain ⟨q1, q2⟩ := sk_bounds
  obtain ⟨h1, h2⟩ := heptRoot_bounds
  have hT := hT_pos
  unfold hW; rw [lt_div_iff₀ hT, div_lt_iff₀ hT]
  have e1 : 2 * c7 * k14 * heptRoot = 2 * ((c7 * k14) * heptRoot) := by ring
  have e2 : 2 * s7 * k14 = 2 * (s7 * k14) := by ring
  rw [e1, e2]
  constructor <;> nlinarith [mul_pos (by linarith : (0 : ℝ) < c7 * k14 - 0.8782)
    (by linarith : (0 : ℝ) < heptRoot - 0.4475), mul_pos (by linarith : (0 : ℝ) < 0.8786 - c7 * k14)
    (by linarith : (0 : ℝ) < 0.4495 - heptRoot)]

/-- **`H² − w² = d²/2`** (system `eq:app-six-heptagon-system`). -/
lemma hept6_HW : heptRoot ^ 2 - hW ^ 2 = hd ^ 2 / 2 := by
  have hq := heptRoot_quadratic
  have hT := hT_pos
  have hwT : hW * (2 * s7 * k14) = 1 - 2 * c7 * k14 * heptRoot := by
    unfold hW; rw [div_mul_cancel₀ _ hT.ne']
  rw [cos2_7] at hq
  have key : (2 * s7 * k14) ^ 2 * (heptRoot ^ 2 - hW ^ 2 - hd ^ 2 / 2) = 0 := by
    linear_combination (2 * heptRoot * c7 * k14 - 2 * k14 * s7 * hW - 1) * hwT + (-2) * hq
      + (2 * k14 ^ 2 * (2 * heptRoot ^ 2 - hd ^ 2)) * s7_sq
      + (-2 * (4 * heptRoot ^ 2 * c7 ^ 2 - 2 * heptRoot ^ 2 - c7 ^ 2 * hd ^ 2 + hd ^ 2)) * k14_sq
      + ((c7 - 1) * (c7 * hd + hd + 1)) * hd_mul
  have := (mul_eq_zero.1 key).resolve_left (pow_pos hT 2).ne'
  linarith

/-! ### Trigonometric constants, numerically -/

lemma trig7_bounds :
    0.7812 < sin (2 * π / 7) ∧ sin (2 * π / 7) < 0.7824 ∧
    0.6232 < cos (2 * π / 7) ∧ cos (2 * π / 7) < 0.6240 ∧
    0.9740 < sin (3 * π / 7) ∧ sin (3 * π / 7) < 0.9759 ∧
    0.2219 < cos (3 * π / 7) ∧ cos (3 * π / 7) < 0.2236 := by
  obtain ⟨c1, c2⟩ := c7_bounds
  obtain ⟨s1, s2⟩ := s7_bounds
  rw [sin2_7, cos2_7, sin3_7, cos3_7]
  have m1 : 0 < (c7 - 0.9009) * (0.9011 - c7) := mul_pos (by linarith) (by linarith)
  have m2 : 0 < (s7 - 0.4336) * (c7 - 0.9009) := mul_pos (by linarith) (by linarith)
  have m3 : 0 < (0.4341 - s7) * (0.9011 - c7) := mul_pos (by linarith) (by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < s7 - 0.4336)
      (by linarith : (0 : ℝ) < c7 - 0.9009)) (by linarith : (0 : ℝ) < c7 - 0.9009)]
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 0.4341 - s7)
      (by linarith : (0 : ℝ) < 0.9011 - c7)) (by linarith : (0 : ℝ) < 0.9011 - c7)]
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < c7 - 0.9009)
      (by linarith : (0 : ℝ) < c7 - 0.9009)) (by linarith : (0 : ℝ) < c7 - 0.9009)]
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 0.9011 - c7)
      (by linarith : (0 : ℝ) < 0.9011 - c7)) (by linarith : (0 : ℝ) < 0.9011 - c7)]

/-! ### The polygon -/

lemma hept6_AA : dot ![heptRoot, heptRoot, 0] ![heptRoot, heptRoot, 0] = (√2 * heptRoot) ^ 2 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, sqrt2_sq]; ring

lemma hept6_BB : dot ![-hW, hW, hd] ![-hW, hW, hd] = (√2 * heptRoot) ^ 2 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, sqrt2_sq]; linear_combination (-2) * hept6_HW

lemma hept6_AB : dot ![heptRoot, heptRoot, 0] ![-hW, hW, hd] = 0 := by
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Centre `(H sin 2α + w cos 2α, H sin 3α + w cos 3α, d c)`. -/
def hept6Cen : Pt := ![heptRoot * sin (2 * π / 7) + hW * cos (2 * π / 7),
  heptRoot * sin (3 * π / 7) + hW * cos (3 * π / 7), hd * c7]

/-- The six-face heptagon: `F(p) = centre + p₁ (H, H, 0) + p₂ (−w, w, d)` on the unit
heptagon `pⱼ = (sin((2j−1)α), −cos((2j−1)α))`. -/
def hept6Poly : RegPoly 7 :=
  RegPoly.ofFrame 7 hept6Cen ![heptRoot, heptRoot, 0] ![-hW, hW, hd] (√2 * heptRoot)
    (by have := heptRoot_bounds.1; positivity) hept6_AA hept6_BB hept6_AB (-(π / 7) - π / 2)

lemma hept6_vertex (j : ℤ) (i : Fin 3) :
    hept6Poly.vertex j i = hept6Cen i + sin ((2 * j - 1) * (π / 7)) * ![heptRoot, heptRoot, 0] i
      - cos ((2 * j - 1) * (π / 7)) * ![-hW, hW, hd] i := by
  rw [hept6Poly, RegPoly.ofFrame_vertex]
  have e : RegPoly.angle 7 j + (-(π / 7) - π / 2) = (2 * j - 1) * (π / 7) - π / 2 := by
    unfold RegPoly.angle; push_cast; ring
  rw [e, cos_sub_pi_div_two, sin_sub_pi_div_two]; ring

/-! `(sin((2j−1)α), cos((2j−1)α))` for `j = 0, …, 6`. -/

lemma hu0 : sin ((2 * ((0 : ℤ) : ℝ) - 1) * (π / 7)) = -s7 ∧ cos ((2 * ((0 : ℤ) : ℝ) - 1) * (π / 7)) = c7 := by
  unfold s7 c7; rw [show (2 * ((0 : ℤ) : ℝ) - 1) * (π / 7) = -(π / 7) by push_cast; ring]; exact ⟨by rw [sin_neg], by rw [cos_neg]⟩

lemma hu1 : sin ((2 * ((1 : ℤ) : ℝ) - 1) * (π / 7)) = s7 ∧ cos ((2 * ((1 : ℤ) : ℝ) - 1) * (π / 7)) = c7 := by
  unfold s7 c7; rw [show (2 * ((1 : ℤ) : ℝ) - 1) * (π / 7) = π / 7 by push_cast; ring]; exact ⟨rfl, rfl⟩

lemma hu2 : sin ((2 * ((2 : ℤ) : ℝ) - 1) * (π / 7)) = sin (3 * π / 7) ∧ cos ((2 * ((2 : ℤ) : ℝ) - 1) * (π / 7)) = cos (3 * π / 7) := by
  rw [show (2 * ((2 : ℤ) : ℝ) - 1) * (π / 7) = 3 * π / 7 by push_cast; ring]; exact ⟨rfl, rfl⟩

lemma hu3 : sin ((2 * ((3 : ℤ) : ℝ) - 1) * (π / 7)) = sin (2 * π / 7) ∧ cos ((2 * ((3 : ℤ) : ℝ) - 1) * (π / 7)) = -cos (2 * π / 7) := by
  rw [show (2 * ((3 : ℤ) : ℝ) - 1) * (π / 7) = π - 2 * π / 7 by push_cast; ring]; exact ⟨by rw [sin_pi_sub], by rw [cos_pi_sub]⟩

lemma hu4 : sin ((2 * ((4 : ℤ) : ℝ) - 1) * (π / 7)) = 0 ∧ cos ((2 * ((4 : ℤ) : ℝ) - 1) * (π / 7)) = -1 := by
  rw [show (2 * ((4 : ℤ) : ℝ) - 1) * (π / 7) = π by push_cast; ring]; exact ⟨by rw [sin_pi], by rw [cos_pi]⟩

lemma hu5 : sin ((2 * ((5 : ℤ) : ℝ) - 1) * (π / 7)) = -sin (2 * π / 7) ∧ cos ((2 * ((5 : ℤ) : ℝ) - 1) * (π / 7)) = -cos (2 * π / 7) := by
  rw [show (2 * ((5 : ℤ) : ℝ) - 1) * (π / 7) = 2 * π / 7 + π by push_cast; ring]; exact ⟨by rw [sin_add_pi], by rw [cos_add_pi]⟩

lemma hu6 : sin ((2 * ((6 : ℤ) : ℝ) - 1) * (π / 7)) = -sin (3 * π / 7) ∧ cos ((2 * ((6 : ℤ) : ℝ) - 1) * (π / 7)) = cos (3 * π / 7) := by
  rw [show (2 * ((6 : ℤ) : ℝ) - 1) * (π / 7) = -(3 * π / 7) + 2 * π by push_cast; ring]; exact ⟨by rw [sin_add_two_pi, sin_neg], by rw [cos_add_two_pi, cos_neg]⟩

lemma hd_bounds : 0.526 < hd ∧ hd < 0.5265 := by
  obtain ⟨c1, c2⟩ := c7_bounds
  have := hd_mul
  have := hd_pos
  constructor <;> nlinarith

lemma hept6_zfact (t : ℝ) (ht1 : -1 ≤ t) (ht2 : t ≤ c7) :
    0 ≤ hd * c7 - t * hd ∧ hd * c7 - t * hd ≤ 1 := by
  have hd0 := hd_pos
  have hdm := hd_mul
  constructor <;> nlinarith [mul_nonneg hd0.le (sub_nonneg.2 ht2),
    mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ t + 1)]

set_option maxHeartbeats 1000000 in
/-- All coordinates lie in `[0, 1]` (the supporting-line conditions, line 3120).
Twenty-one interval checks; the heartbeat limit is raised for this one declaration. -/
lemma hept6_cube (j : ℤ) (h0 : 0 ≤ j) (h7 : j < 7) : InCube (hept6Poly.vertex j) := by
  obtain ⟨c1, c2⟩ := c7_bounds
  obtain ⟨s1, s2⟩ := s7_bounds
  obtain ⟨h1, h2⟩ := heptRoot_bounds
  obtain ⟨w1, w2⟩ := hW_bounds
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := trig7_bounds
  have hdm := hd_mul
  have hd0 := hd_pos
  have hwT : hW * (2 * s7 * k14) = 1 - 2 * c7 * k14 * heptRoot := by
    unfold hW; rw [div_mul_cancel₀ _ hT_pos.ne']
  have contact : heptRoot * (sin (2 * π / 7) + sin (3 * π / 7))
      + hW * (cos (2 * π / 7) + cos (3 * π / 7)) = 1 := by
    rw [hS_eq, hT_eq]; linear_combination hwT
  -- product bounds, in both orders
  have H0 : (0 : ℝ) ≤ heptRoot := by linarith
  have W0 : (0 : ℝ) ≤ hW := by linarith
  have q1 : (0.4475 : ℝ) * 0.4336 < heptRoot * s7 := mul_lt_mul'' h1 s1 (by norm_num) (by norm_num)
  have q2 : heptRoot * s7 < 0.4495 * 0.4341 := mul_lt_mul'' h2 s2 H0 (by linarith)
  have q3 : (0.4475 : ℝ) * 0.7812 < heptRoot * sin (2 * π / 7) :=
    mul_lt_mul'' h1 t1 (by norm_num) (by norm_num)
  have q4 : heptRoot * sin (2 * π / 7) < 0.4495 * 0.7824 := mul_lt_mul'' h2 t2 H0 (by linarith)
  have q5 : (0.4475 : ℝ) * 0.9740 < heptRoot * sin (3 * π / 7) :=
    mul_lt_mul'' h1 t5 (by norm_num) (by norm_num)
  have q6 : heptRoot * sin (3 * π / 7) < 0.4495 * 0.9759 := mul_lt_mul'' h2 t6 H0 (by linarith)
  have q7 : (0.248 : ℝ) * 0.9009 < hW * c7 := mul_lt_mul'' w1 c1 (by norm_num) (by norm_num)
  have q8 : hW * c7 < 0.2535 * 0.9011 := mul_lt_mul'' w2 c2 W0 (by linarith)
  have q9 : (0.248 : ℝ) * 0.6232 < hW * cos (2 * π / 7) :=
    mul_lt_mul'' w1 t3 (by norm_num) (by norm_num)
  have q10 : hW * cos (2 * π / 7) < 0.2535 * 0.6240 := mul_lt_mul'' w2 t4 W0 (by linarith)
  have q11 : (0.248 : ℝ) * 0.2219 < hW * cos (3 * π / 7) :=
    mul_lt_mul'' w1 t7 (by norm_num) (by norm_num)
  have q12 : hW * cos (3 * π / 7) < 0.2535 * 0.2236 := mul_lt_mul'' w2 t8 W0 (by linarith)
  have r1 : s7 * heptRoot = heptRoot * s7 := mul_comm _ _
  have r2 : sin (2 * π / 7) * heptRoot = heptRoot * sin (2 * π / 7) := mul_comm _ _
  have r3 : sin (3 * π / 7) * heptRoot = heptRoot * sin (3 * π / 7) := mul_comm _ _
  have r4 : c7 * hW = hW * c7 := mul_comm _ _
  have r5 : cos (2 * π / 7) * hW = hW * cos (2 * π / 7) := mul_comm _ _
  have r6 : cos (3 * π / 7) * hW = hW * cos (3 * π / 7) := mul_comm _ _
  have contact' : heptRoot * sin (2 * π / 7) + heptRoot * sin (3 * π / 7)
      + hW * cos (2 * π / 7) + hW * cos (3 * π / 7) = 1 := by linear_combination contact
  have V := hept6_vertex
  have zfact := hept6_zfact
  have hdc : hd * c7 = 1 - hd := by linarith
  have hdb := hd_bounds
  have d1 : cos (2 * π / 7) * hd ≤ 0.6240 * hd := mul_le_mul_of_nonneg_right t4.le hd0.le
  have d2 : 0.6232 * hd ≤ cos (2 * π / 7) * hd := mul_le_mul_of_nonneg_right t3.le hd0.le
  have d3 : cos (3 * π / 7) * hd ≤ 0.2236 * hd := mul_le_mul_of_nonneg_right t8.le hd0.le
  have d4 : 0.2219 * hd ≤ cos (3 * π / 7) * hd := mul_le_mul_of_nonneg_right t7.le hd0.le
  have d5 : c7 * hd = hd * c7 := mul_comm _ _
  intro i
  rw [V]
  rcases hept_cases h0 h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hu0, hu1, hu2, hu3, hu4, hu5, hu6] <;> fin_cases i <;>
    simp [hept6Cen] <;>
    constructor <;> linarith

/-- The seven contacts (lines 3075 and 2980). -/
lemma hept6_contacts :
    hept6Poly.vertex 0 2 = 0 ∧ hept6Poly.vertex 1 2 = 0 ∧ hept6Poly.vertex 2 0 = 1 ∧
    hept6Poly.vertex 3 1 = 1 ∧ hept6Poly.vertex 4 2 = 1 ∧ hept6Poly.vertex 5 0 = 0 ∧
    hept6Poly.vertex 6 1 = 0 := by
  have hdm := hd_mul
  have hwT : hW * (2 * s7 * k14) = 1 - 2 * c7 * k14 * heptRoot := by
    unfold hW; rw [div_mul_cancel₀ _ hT_pos.ne']
  have contact : heptRoot * (sin (2 * π / 7) + sin (3 * π / 7))
      + hW * (cos (2 * π / 7) + cos (3 * π / 7)) = 1 := by
    rw [hS_eq, hT_eq]; linear_combination hwT
  have V := hept6_vertex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [V, hu0.1, hu0.2]; simp [hept6Cen]; ring
  · rw [V, hu1.1, hu1.2]; simp [hept6Cen]; ring
  · rw [V, hu2.1, hu2.2]; simp [hept6Cen]; linear_combination contact
  · rw [V, hu3.1, hu3.2]; simp [hept6Cen]; linear_combination contact
  · rw [V, hu4.1, hu4.2]; simp [hept6Cen]; linear_combination hdm
  · rw [V, hu5.1, hu5.2]; simp [hept6Cen]; ring
  · rw [V, hu6.1, hu6.2]; simp [hept6Cen]; ring

lemma hept6Poly_inscribed : Inscribed hept6Poly := by
  obtain ⟨z0, z1, x2, y3, z4, x5, y6⟩ := hept6_contacts
  apply inscribed_of' (by norm_num)
  · exact fun j h0 h7 => hept6_cube j h0 h7
  · intro j h0 h7
    rcases hept_cases h0 h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl z0⟩
    · exact ⟨2, Or.inl z1⟩
    · exact ⟨0, Or.inr x2⟩
    · exact ⟨1, Or.inr y3⟩
    · exact ⟨2, Or.inr z4⟩
    · exact ⟨0, Or.inl x5⟩
    · exact ⟨1, Or.inl y6⟩
  · intro i v hv
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rcases hv with rfl | rfl
    · exact ⟨2, by rw [x2]; norm_num⟩
    · exact ⟨5, by rw [x5]; norm_num⟩
    · exact ⟨3, by rw [y3]; norm_num⟩
    · exact ⟨6, by rw [y6]; norm_num⟩
    · exact ⟨4, by rw [z4]; norm_num⟩
    · exact ⟨0, by rw [z0]; norm_num⟩

lemma hept6Poly_side : hept6Poly.side = sHept6 := by
  simp only [RegPoly.side, hept6Poly, RegPoly.ofFrame_R, sHept6]
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num]; ring

theorem hept6_mem : sHept6 ∈ SideLengths 7 := ⟨hept6Poly, hept6Poly_inscribed, hept6Poly_side⟩

end NgonsOnCube
