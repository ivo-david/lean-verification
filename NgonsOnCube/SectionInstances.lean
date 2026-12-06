import NgonsOnCube.SectionShapes
import NgonsOnCube.Square
import NgonsOnCube.Pentagon
import NgonsOnCube.Octagon

/-!
# Whole sections of the paper's explicit polygons

* `hept4_whole_section`, `hept5_whole_section`, `hept6_whole_section` (appendix "The three
  heptagons", lines 3015–3022, 3054–3067, 3120–3122): the complete cube sections in the
  planes of the case I, II and III heptagons have exactly 4, 5 and 6 corners.
* `hept4_corner_triangle`, `hept5_corner_triangle` (line 1471): the planes cut the
  nonnegative octant in isosceles triangles with apex angles `π/7` and `3π/7`, that is
  `180°/7` and `540°/7`, which contain the heptagons.
* `tilted_pentagon_section_shapes` (lines 1846, 3179–3180): in the tilted pentagon family the
  whole section is a pentagon before the corner contact and a hexagon after it.
* `square_family_sections` (line 851) and `pentagon_family_sections` (line 984): the whole
  sections of the parallel families are triangles, quadrilaterals and hexagons, and
  triangles and trapezoids, respectively.
* `octagon_tilt_rhombus` (line 2661): at `k = 1` the plane contains a main diagonal, the whole
  section is a rhombus with diagonals `√3` and `√2`, and all eight octagon vertices are
  outside the cube.
* `diagonal_hexagon_ratio` (line 1639): the alternating side ratio of the diagonal
  hexagonal sections takes every value in `(0, 1]`.
-/

noncomputable section

open Real Set

namespace NgonsOnCube

/-! ### Case I heptagon -/

/-- The level `A = 2λc(1+b)` of the case I plane `x + y + Bz = A` (line 3015). -/
def heptA4 : ℝ := 2 * hlam * c7 * (1 + b7)
/-- The slope `B = 2λb/d` of the case I plane (line 3015). -/
def heptB4 : ℝ := 2 * hlam * b7 / hd

lemma b7_eq : b7 = 4 * c7 ^ 3 - 3 * c7 := cos3_7

private lemma two_pi_div_seven : ((7 : ℕ) : ℝ) = 7 := by norm_num

lemma hept4_frame :
    hept4Poly.a = ![hlam * (2 * c7 ^ 2 - 1), -(hlam * b7), -(hd * c7)] ∧
    hept4Poly.b = ![-(hlam * (2 * s7 * c7)), hlam * (s7 * (4 * c7 ^ 2 - 1)), -(hd * s7)] ∧
    hept4Poly.c = ![hlam * c7, hlam * c7, hd * c7] := by
  refine ⟨?_, ?_, rfl⟩ <;> funext i <;> fin_cases i
  · show -(hlam * cos (2 * π * (5 / 2) / ((7 : ℕ) : ℝ))) = hlam * (2 * c7 ^ 2 - 1)
    rw [two_pi_div_seven, show 2 * π * (5 / 2) / 7 = π - 2 * π / 7 by ring, cos_pi_sub, cos2_7]
    ring
  · show -(hlam * cos (2 * π * (11 / 2) / ((7 : ℕ) : ℝ))) = -(hlam * b7)
    rw [two_pi_div_seven, show 2 * π * (11 / 2) / 7 = 2 * π - 3 * π / 7 by ring,
      cos_two_pi_sub]; rfl
  · show -(hd * cos (2 * π * (1 / 2) / ((7 : ℕ) : ℝ))) = -(hd * c7)
    rw [two_pi_div_seven, show 2 * π * (1 / 2) / 7 = π / 7 by ring]; rfl
  · show -(hlam * sin (2 * π * (5 / 2) / ((7 : ℕ) : ℝ))) = -(hlam * (2 * s7 * c7))
    rw [two_pi_div_seven, show 2 * π * (5 / 2) / 7 = π - 2 * π / 7 by ring, sin_pi_sub, sin2_7]
  · show -(hlam * sin (2 * π * (11 / 2) / ((7 : ℕ) : ℝ))) = hlam * (s7 * (4 * c7 ^ 2 - 1))
    rw [two_pi_div_seven, show 2 * π * (11 / 2) / 7 = 2 * π - 3 * π / 7 by ring,
      sin_two_pi_sub, sin3_7]; ring
  · show -(hd * sin (2 * π * (1 / 2) / ((7 : ℕ) : ℝ))) = -(hd * s7)
    rw [two_pi_div_seven, show 2 * π * (1 / 2) / 7 = π / 7 by ring]; rfl

private lemma heptB4_mul : heptB4 * hd = 2 * hlam * (4 * c7 ^ 3 - 3 * c7) := by
  rw [← b7_eq]; unfold heptB4; field_simp [hd_pos.ne']

lemma hept4_plane : hept4Poly.wholeSection = planeSection ![1, 1, heptB4] heptA4 := by
  obtain ⟨ha, hb, hc⟩ := hept4_frame
  have hB := heptB4_mul
  have cub := c7_cubic
  have hu : (![1, 1, heptB4] : Pt) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [wholeSection_eq_planeSection hept4Poly hu ?_ ?_]
  · congr 1
    rw [hc, dot_vec, heptA4, b7_eq]
    linear_combination c7 * hB
  · rw [ha, dot_vec, b7_eq]
    linear_combination (-c7) * hB + (-hlam * (c7 + 1)) * cub
  · rw [hb, dot_vec]
    linear_combination (-s7) * hB + (-hlam * s7) * cub

private lemma sqrt2c7_bounds : 1.3423 < √(2 * c7) ∧ √(2 * c7) < 1.3425 := by
  have h := sqrt2c7_sq
  have h0 := Real.sqrt_nonneg (2 * c7)
  obtain ⟨c1, c2⟩ := c7_bounds
  constructor <;> nlinarith

private lemma hlam_bounds : 0.3918 < hlam ∧ hlam < 0.3922 := by
  obtain ⟨s1, s2⟩ := sqrt2c7_bounds
  obtain ⟨c1, c2⟩ := c7_bounds
  have e : hlam * ((1 + c7) * √(2 * c7)) = 1 := by
    unfold hlam; field_simp
  have p : 0 < (1 + c7) * √(2 * c7) := by positivity
  have lo : 2.5515 < (1 + c7) * √(2 * c7) := by nlinarith
  have hi : (1 + c7) * √(2 * c7) < 2.5523 := by nlinarith
  have hl := hlam_pos
  constructor <;> nlinarith

lemma heptAB4_bounds : 0 < heptB4 ∧ heptB4 < heptA4 ∧ heptA4 < 1 := by
  obtain ⟨l1, l2⟩ := hlam_bounds
  obtain ⟨c1, c2⟩ := c7_bounds
  have hb := trig7_bounds
  have b1 : 0.2219 < b7 := hb.2.2.2.2.2.2.1
  have b2 : b7 < 0.2236 := hb.2.2.2.2.2.2.2
  have hB : heptB4 = 2 * hlam * b7 * (1 + c7) := by
    unfold heptB4 hd; field_simp
  rw [hB]; unfold heptA4
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [mul_pos (by linarith : (0:ℝ) < hlam) (by linarith : (0:ℝ) < c7 - b7)]
  · have : hlam * c7 < 0.3922 * 0.9011 := mul_lt_mul'' l2 c2 (by linarith) (by linarith)
    nlinarith

/-- **The case I section** (lines 3015–3022): the whole cube section in the plane of the
case I heptagon is the plane section `x + y + Bz = A` with `0 < A − B < A < 1`, and it is a
quadrilateral: its extreme points are exactly four distinct points. -/
theorem hept4_whole_section :
    hept4Poly.wholeSection = planeSection ![1, 1, heptB4] heptA4 ∧
      0 < heptA4 - heptB4 ∧ heptA4 < 1 ∧
      hept4Poly.wholeSection.extremePoints ℝ = Set.range (quad11k heptB4 heptA4) ∧
      Function.Injective (quad11k heptB4 heptA4) ∧
      (hept4Poly.wholeSection.extremePoints ℝ).ncard = 4 := by
  obtain ⟨b0, b1, b2⟩ := heptAB4_bounds
  obtain ⟨e, inj⟩ := section_11k_quad b0 b1 b2
  have e' : hept4Poly.wholeSection.extremePoints ℝ = Set.range (quad11k heptB4 heptA4) := by
    rw [hept4_plane, e]
  exact ⟨hept4_plane, by linarith, b2, e', inj, ncard_extreme_of_range e' inj⟩

/-! ### Case II heptagon -/

/-- `γ = √(2b)/(2 cos 2α)`, equal to the paper's `√(b/(1−b))` (`heptG5_eq`). -/
def heptG5 : ℝ := √(2 * b7) / (2 * cos (2 * π / 7))
/-- `η = d√(2b) + 2dcγ` (line 3057). -/
def heptE5 : ℝ := hd * √(2 * b7) + 2 * hd * c7 * heptG5

private lemma C2_pos : 0 < cos (2 * π / 7) := by linarith [trig7_bounds.2.2.1]

private lemma heptG5_mul : heptG5 * (2 * (2 * c7 ^ 2 - 1)) = √(2 * b7) := by
  rw [← cos2_7]; unfold heptG5; field_simp [C2_pos.ne']

private lemma two_C2_sq : 2 * (2 * c7 ^ 2 - 1) ^ 2 = 1 - b7 := by
  rw [b7_eq]; linear_combination (c7 + 1) * c7_cubic

/-- The paper's form of `γ` (line 3056). -/
lemma heptG5_eq : heptG5 = √(b7 / (1 - b7)) := by
  have hb := b7_pos; have hb1 := b7_lt_half
  have C := C2_pos
  rw [cos2_7] at C
  have g0 : 0 ≤ heptG5 := by unfold heptG5; rw [cos2_7]; positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by apply div_nonneg <;> linarith) g0]
  have m := heptG5_mul
  have q : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith)
  have t := two_C2_sq
  rw [div_eq_iff (by linarith)]
  have : heptG5 ^ 2 * (2 * (2 * c7 ^ 2 - 1)) ^ 2 = 2 * b7 := by rw [← q, ← m]; ring
  nlinarith

lemma hept5_frame :
    hept5Poly.a = ![hd * (2 * c7 ^ 2 - 1), hd * √(2 * b7) * b7, -(hd * c7)] ∧
    hept5Poly.b = ![-(hd * (2 * s7 * c7)), hd * √(2 * b7) * (s7 * (4 * c7 ^ 2 - 1)), -(hd * s7)] ∧
    hept5Poly.c = ![hd * c7, hd * √(2 * b7), hd * c7] := by
  refine ⟨?_, ?_, rfl⟩ <;> funext i <;> fin_cases i
  · show -(hd * cos (2 * π * (5 / 2) / ((7 : ℕ) : ℝ))) = hd * (2 * c7 ^ 2 - 1)
    rw [two_pi_div_seven, show 2 * π * (5 / 2) / 7 = π - 2 * π / 7 by ring, cos_pi_sub, cos2_7]
    ring
  · show -(hd * √(2 * b7) * cos (2 * π * 5 / ((7 : ℕ) : ℝ))) = hd * √(2 * b7) * b7
    rw [two_pi_div_seven, show 2 * π * 5 / 7 = 3 * π / 7 + π by ring, cos_add_pi,
      show cos (3 * π / 7) = b7 from rfl]; ring
  · show -(hd * cos (2 * π * (1 / 2) / ((7 : ℕ) : ℝ))) = -(hd * c7)
    rw [two_pi_div_seven, show 2 * π * (1 / 2) / 7 = π / 7 by ring]; rfl
  · show -(hd * sin (2 * π * (5 / 2) / ((7 : ℕ) : ℝ))) = -(hd * (2 * s7 * c7))
    rw [two_pi_div_seven, show 2 * π * (5 / 2) / 7 = π - 2 * π / 7 by ring, sin_pi_sub, sin2_7]
  · show -(hd * √(2 * b7) * sin (2 * π * 5 / ((7 : ℕ) : ℝ))) =
      hd * √(2 * b7) * (s7 * (4 * c7 ^ 2 - 1))
    rw [two_pi_div_seven, show 2 * π * 5 / 7 = 3 * π / 7 + π by ring, sin_add_pi, sin3_7]; ring
  · show -(hd * sin (2 * π * (1 / 2) / ((7 : ℕ) : ℝ))) = -(hd * s7)
    rw [two_pi_div_seven, show 2 * π * (1 / 2) / 7 = π / 7 by ring]; rfl

lemma hept5_plane : hept5Poly.wholeSection = planeSection ![heptG5, 1, heptG5] heptE5 := by
  obtain ⟨ha, hb, hc⟩ := hept5_frame
  have hg := heptG5_mul
  have cub := c7_cubic
  have hu : (![heptG5, 1, heptG5] : Pt) ≠ 0 := fun h => by simpa using congrFun h 1
  rw [wholeSection_eq_planeSection hept5Poly hu ?_ ?_]
  · congr 1
    rw [hc, dot_vec, heptE5]; ring
  · rw [ha, dot_vec]
    linear_combination (hd * √(2 * b7)) * b7_eq + (-c7 * hd * (4 * c7 ^ 2 - 3)) * hg +
      (hd * heptG5 * (c7 + 1) * (2 * c7 - 1)) * cub
  · rw [hb, dot_vec]
    linear_combination (-hd * s7 * (2 * c7 - 1) * (2 * c7 + 1)) * hg +
      (hd * heptG5 * s7 * (2 * c7 + 1)) * cub

private lemma sqrt2b7_bounds : 0.666 < √(2 * b7) ∧ √(2 * b7) < 0.6688 := by
  have hb := trig7_bounds
  have b1 : 0.2219 < b7 := hb.2.2.2.2.2.2.1
  have b2 : b7 < 0.2236 := hb.2.2.2.2.2.2.2
  have q : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith)
  have h0 := Real.sqrt_nonneg (2 * b7)
  constructor <;> nlinarith

lemma heptGE5_bounds : 0.533 < heptG5 ∧ heptG5 < 0.537 ∧ 0.85 < heptE5 ∧ heptE5 < 0.87 := by
  obtain ⟨q1, q2⟩ := sqrt2b7_bounds
  have hb := trig7_bounds
  have C1 : 0.6232 < cos (2 * π / 7) := hb.2.2.1
  have C2 : cos (2 * π / 7) < 0.6240 := hb.2.2.2.1
  obtain ⟨c1, c2⟩ := c7_bounds
  obtain ⟨d1, d2⟩ := hd_bounds
  have m : heptG5 * (2 * cos (2 * π / 7)) = √(2 * b7) := by
    unfold heptG5; field_simp [C2_pos.ne']
  have g1 : 0.533 < heptG5 := by nlinarith
  have g2 : heptG5 < 0.537 := by nlinarith
  refine ⟨g1, g2, ?_, ?_⟩ <;> unfold heptE5
  · have : 0.85 < hd * (√(2 * b7) + 2 * c7 * heptG5) := by
      have : 1.62 < √(2 * b7) + 2 * c7 * heptG5 := by nlinarith
      nlinarith
    linarith
  · have : hd * (√(2 * b7) + 2 * c7 * heptG5) < 0.87 := by
      have : √(2 * b7) + 2 * c7 * heptG5 < 1.65 := by nlinarith
      nlinarith
    linarith

/-- **The case II section** (lines 3054–3067): the whole section in the plane of the case II
heptagon is `γ(x+z) + y = η` with `γ < η < 2γ` and `η < 1`, and it is a pentagon. -/
theorem hept5_whole_section :
    hept5Poly.wholeSection = planeSection ![heptG5, 1, heptG5] heptE5 ∧
      heptG5 < heptE5 ∧ heptE5 < 2 * heptG5 ∧ heptE5 < 1 ∧
      hept5Poly.wholeSection.extremePoints ℝ = Set.range (pentG heptG5 heptE5) ∧
      Function.Injective (pentG heptG5 heptE5) ∧
      (hept5Poly.wholeSection.extremePoints ℝ).ncard = 5 := by
  obtain ⟨g1, g2, e1, e2⟩ := heptGE5_bounds
  obtain ⟨e, inj⟩ := section_g1g_pent (g := heptG5) (e := heptE5) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have e' : hept5Poly.wholeSection.extremePoints ℝ = Set.range (pentG heptG5 heptE5) := by
    rw [hept5_plane, e]
  exact ⟨hept5_plane, by linarith, by linarith, by linarith, e', inj,
    ncard_extreme_of_range e' inj⟩

/-! ### Case III heptagon -/

/-- The slope `m = 2w/d` of the case III plane `x − y + m z = e`. -/
def heptM6 : ℝ := 2 * hW / hd
/-- The level of the case III plane. -/
def heptE6 : ℝ := dot ![1, -1, heptM6] hept6Cen

lemma hept6_plane : hept6Poly.wholeSection = planeSection ![1, -1, heptM6] heptE6 := by
  have hu : (![1, -1, heptM6] : Pt) ≠ 0 := fun h => by simpa using congrFun h 0
  have hd0 := hd_pos
  have hM : heptM6 * hd = 2 * hW := by unfold heptM6; field_simp
  rw [wholeSection_eq_planeSection hept6Poly hu ?_ ?_]
  · rfl
  · simp only [hept6Poly, RegPoly.ofFrame, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination sin (-(π / 7) - π / 2) * hM
  · simp only [hept6Poly, RegPoly.ofFrame, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination cos (-(π / 7) - π / 2) * hM

lemma heptME6_bounds : 0.4 < heptE6 ∧ heptE6 < 0.5 ∧ 0.94 < heptM6 ∧ heptM6 < 0.97 := by
  obtain ⟨h1, h2⟩ := heptRoot_bounds
  obtain ⟨w1, w2⟩ := hW_bounds
  obtain ⟨d1, d2⟩ := hd_bounds
  obtain ⟨c1, c2⟩ := c7_bounds
  have hb := trig7_bounds
  obtain ⟨S1, S2, C1, C2, T1, T2, B1, B2⟩ := hb
  have hM : heptM6 * hd = 2 * hW := by unfold heptM6; field_simp [hd_pos.ne']
  have e : heptE6 = heptRoot * (sin (2 * π / 7) - sin (3 * π / 7)) +
      hW * (cos (2 * π / 7) - cos (3 * π / 7)) + heptM6 * (hd * c7) := by
    simp only [heptE6, hept6Cen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dot]; ring
  have m1 : 0.94 < heptM6 := by nlinarith
  have m2 : heptM6 < 0.97 := by nlinarith
  have hc : heptM6 * (hd * c7) = 2 * hW * c7 := by rw [← hM]; ring
  rw [e, hc]
  refine ⟨?_, ?_, m1, m2⟩
  · nlinarith [mul_pos (by linarith : (0:ℝ) < heptRoot) (by linarith : (0:ℝ) < 0.1947 +
      (sin (2 * π / 7) - sin (3 * π / 7))), mul_pos (by linarith : (0:ℝ) < hW)
      (by linarith : (0:ℝ) < cos (2 * π / 7) - cos (3 * π / 7) - 0.39)]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < heptRoot) (by linarith : (0:ℝ) < -0.19 -
      (sin (2 * π / 7) - sin (3 * π / 7))), mul_pos (by linarith : (0:ℝ) < hW)
      (by linarith : (0:ℝ) < 0.41 - (cos (2 * π / 7) - cos (3 * π / 7)))]

/-- **The case III section** (lines 3120–3122): the whole section in the plane of the case III
heptagon is a hexagon with a corner in the relative interior of an edge of every cube face. -/
theorem hept6_whole_section :
    hept6Poly.wholeSection = planeSection ![1, -1, heptM6] heptE6 ∧
      0 < heptE6 ∧ heptE6 < heptM6 ∧ heptM6 < 1 ∧
      hept6Poly.wholeSection.extremePoints ℝ = Set.range (hexM heptM6 heptE6) ∧
      Function.Injective (hexM heptM6 heptE6) ∧
      (hept6Poly.wholeSection.extremePoints ℝ).ncard = 6 := by
  obtain ⟨e1, e2, m1, m2⟩ := heptME6_bounds
  obtain ⟨e, inj⟩ := section_1m_hex (m := heptM6) (e := heptE6) (by linarith) (by linarith)
    (by linarith)
  have e' : hept6Poly.wholeSection.extremePoints ℝ = Set.range (hexM heptM6 heptE6) := by
    rw [hept6_plane, e]
  exact ⟨hept6_plane, by linarith, by linarith, by linarith, e', inj,
    ncard_extreme_of_range e' inj⟩

/-! ### The isosceles corner triangles (line 1471) -/

/-- The cut of the nonnegative octant by `dot u p = h`. -/
def octantSection (u : Pt) (h : ℝ) : Set Pt := {p | (∀ i, 0 ≤ p i) ∧ dot u p = h}

/-- The angle at `p` between the directions to `q` and `r`. -/
def vertexAngle (p q r : Pt) : ℝ := arccos (dot (q - p) (r - p) / (eDist p q * eDist p r))

/-- The octant cut by `a x + b y + c z = h` with positive coefficients is the triangle on
the axis intercepts. -/
lemma octantSection_eq {a b c h : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    octantSection ![a, b, c] h =
      convexHull ℝ (Set.range ![![h / a, 0, 0], ![0, h / b, 0], ![0, 0, h / c]]) := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp, hs⟩
    have hs' : a * p 0 + b * p 1 + c * p 2 = h := hs
    have mem : ∀ i, (![![h / a, 0, 0], ![0, h / b, 0], ![0, 0, h / c]] : Fin 3 → Pt) i ∈
        convexHull ℝ (Set.range ![![h / a, 0, 0], ![0, h / b, 0], ![0, 0, h / c]]) :=
      fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have key := (convex_convexHull ℝ (Set.range
      ![![h / a, 0, 0], ![0, h / b, 0], ![0, 0, h / c]])).sum_mem
      (t := Finset.univ) (w := ![a * p 0 / h, b * p 1 / h, c * p 2 / h])
      (z := ![![h / a, 0, 0], ![0, h / b, 0], ![0, 0, h / c]])
      (by intro i _; fin_cases i <;> simp <;> have := hp 0 <;> have := hp 1 <;>
        have := hp 2 <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp; linarith [hs'])
      (fun i _ => mem i)
    convert key using 1
    funext i
    simp [Fin.sum_univ_three]
    fin_cases i <;> simp <;> field_simp
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> refine ⟨fun l => ?_, ?_⟩ <;> (try fin_cases l) <;>
        simp [dot_vec] <;> (try positivity) <;> field_simp
    · intro x hx y hy s t hs ht hst
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hx.1 i; have := hy.1 i; positivity
      · have e1 := hx.2; have e2 := hy.2
        simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
        linear_combination s * e1 + t * e2 + h * hst

private lemma vertex_mem_wholeSection {n : ℕ} {P : RegPoly n} (hP : Inscribed P) (j : ℤ) :
    P.vertex j ∈ P.wholeSection :=
  ⟨inCube_of_onSurface (hP.1 j), cos (RegPoly.angle n j), sin (RegPoly.angle n j), rfl⟩

private lemma octant_of_section {u p : Pt} {h : ℝ} (hp : p ∈ planeSection u h) :
    p ∈ octantSection u h := ⟨fun i => (hp.1 i).1, hp.2⟩

private lemma sqDist_vec (a b c a' b' c' : ℝ) :
    sqDist ![a, b, c] ![a', b', c'] = (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 := by
  simp [sqDist, dot]; ring

private lemma vertexAngle_eq {p q r : Pt} {x : ℝ} (hq : sqDist p q = sqDist p r)
    (hpos : 0 < sqDist p q) (hx : dot (q - p) (r - p) = x * sqDist p q)
    {α : ℝ} (hα : cos α = x) (α0 : 0 ≤ α) (απ : α ≤ π) :
    eDist p q = eDist p r ∧ vertexAngle p q r = α := by
  have ee : eDist p q = eDist p r := by unfold eDist; rw [hq]
  refine ⟨ee, ?_⟩
  unfold vertexAngle
  rw [← ee, show eDist p q * eDist p q = sqDist p q by
    unfold eDist; exact Real.mul_self_sqrt hpos.le, hx, mul_div_assoc,
    div_self hpos.ne', mul_one, ← hα, arccos_cos α0 απ]

/-- **The case I triangle** (line 1471): the plane of the case I heptagon cuts the
nonnegative octant in an isosceles triangle with apex `(0, 0, A/B)` and apex angle
`π/7 = 180°/7`. The triangle contains every vertex of the heptagon. -/
theorem hept4_corner_triangle :
    octantSection ![1, 1, heptB4] heptA4 =
      convexHull ℝ (Set.range ![![heptA4, 0, 0], ![0, heptA4, 0], ![0, 0, heptA4 / heptB4]]) ∧
    (∀ j, hept4Poly.vertex j ∈ octantSection ![1, 1, heptB4] heptA4) ∧
    eDist ![0, 0, heptA4 / heptB4] ![heptA4, 0, 0] =
      eDist ![0, 0, heptA4 / heptB4] ![0, heptA4, 0] ∧
    vertexAngle ![0, 0, heptA4 / heptB4] ![heptA4, 0, 0] ![0, heptA4, 0] = π / 7 := by
  obtain ⟨b0, b1, b2⟩ := heptAB4_bounds
  have A0 : 0 < heptA4 := by linarith
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [octantSection_eq (by norm_num) (by norm_num) b0 A0]; simp
  · have h := vertex_mem_wholeSection hept4Poly_inscribed j
    rw [hept4_plane] at h; exact octant_of_section h
  · -- `B² = (1 − c)/c`, so the cosine of the apex angle is `c = cos(π/7)`.
    have hB2 : heptB4 ^ 2 * c7 = 1 - c7 := by
      have hd0 := hd_pos; have hc0 := c7_pos
      have e1 : heptB4 ^ 2 * c7 = 2 * b7 ^ 2 := by
        unfold heptB4; rw [div_pow, mul_pow, mul_pow, hlam_sq]; field_simp
      have e2 : 2 * b7 ^ 2 = 1 - c7 := by
        rw [b7_eq]; linear_combination ((c7 + 1) * (4 * c7 ^ 2 - 2 * c7 - 1)) * c7_cubic
      rw [e1, e2]
    have c0 := c7_pos; have c1 := c7_lt_one
    have q : heptA4 / heptB4 * heptB4 = heptA4 := by field_simp
    apply vertexAngle_eq (x := c7)
    · rw [sqDist_vec, sqDist_vec]; ring
    · rw [sqDist_vec]; norm_num; positivity
    · simp only [sqDist_vec, dot, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hB : heptB4 ≠ 0 := b0.ne'
      field_simp
      linear_combination (-heptA4 ^ 2) * hB2
    · rfl
    · positivity
    · linarith [pi_pos]

/-- **The case II triangle** (line 1471): the plane of the case II heptagon cuts the
nonnegative octant in an isosceles triangle with apex `(0, η, 0)` and apex angle
`3π/7 = 540°/7`. The triangle contains every vertex of the heptagon. -/
theorem hept5_corner_triangle :
    octantSection ![heptG5, 1, heptG5] heptE5 =
      convexHull ℝ (Set.range
        ![![heptE5 / heptG5, 0, 0], ![0, heptE5, 0], ![0, 0, heptE5 / heptG5]]) ∧
    (∀ j, hept5Poly.vertex j ∈ octantSection ![heptG5, 1, heptG5] heptE5) ∧
    eDist ![0, heptE5, 0] ![heptE5 / heptG5, 0, 0] =
      eDist ![0, heptE5, 0] ![0, 0, heptE5 / heptG5] ∧
    vertexAngle ![0, heptE5, 0] ![heptE5 / heptG5, 0, 0] ![0, 0, heptE5 / heptG5] =
      3 * π / 7 := by
  obtain ⟨g1, g2, e1, e2⟩ := heptGE5_bounds
  have g0 : 0 < heptG5 := by linarith
  have E0 : 0 < heptE5 := by linarith
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [octantSection_eq g0 (by norm_num) g0 E0]; simp
  · have h := vertex_mem_wholeSection hept5Poly_inscribed j
    rw [hept5_plane] at h; exact octant_of_section h
  · -- `γ² (1 − b) = b`, so the cosine of the apex angle is `b = cos(3π/7)`.
    have hb := b7_pos; have hb1 := b7_lt_half
    have hg2 : heptG5 ^ 2 * (1 - b7) = b7 := by
      have m := heptG5_mul
      have q : √(2 * b7) ^ 2 = 2 * b7 := Real.sq_sqrt (by linarith)
      have t := two_C2_sq
      have : heptG5 ^ 2 * (2 * (2 * c7 ^ 2 - 1)) ^ 2 = 2 * b7 := by rw [← q, ← m]; ring
      nlinarith
    apply vertexAngle_eq (x := b7)
    · rw [sqDist_vec, sqDist_vec]; ring
    · rw [sqDist_vec]; norm_num; positivity
    · simp only [sqDist_vec, dot, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp
      linear_combination (heptE5 ^ 2) * hg2
    · rfl
    · positivity
    · linarith [pi_pos]

/-! ### The tilted pentagon family before and after the corner contact -/

private lemma tp_height_bounds {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) :
    1 < tpHeight r ∧ tpHeight r < 2 := by
  obtain ⟨a1, a2⟩ := tpR0_bounds
  obtain ⟨m1, m2⟩ := tpRmax_bounds
  obtain ⟨p1, p2⟩ := phi_bounds
  unfold tpHeight; constructor <;> nlinarith

private lemma tp_slope_cmp {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) :
    (tpHeight r < tpSlope r ↔ tpZ r < ccRHS r) ∧ (tpSlope r < tpHeight r ↔ ccRHS r < tpZ r) ∧
      tpHeight r - tpSlope r < 1 := by
  obtain ⟨-, -, z0, z1⟩ := tp_range h0 h1
  obtain ⟨H1, H2⟩ := tp_height_bounds h0 h1
  have hr := (tp_range h0 h1).1
  obtain ⟨m1, m2⟩ := tpRmax_bounds
  have hH : 0 < tpHeight r := by linarith
  have eR : ccRHS r = (tpHeight r - r) / tpHeight r := by
    rw [eq_div_iff hH.ne']; unfold ccRHS
    have : tpHeight r = 2 * phi * (1 - r) := rfl
    rw [← this, sub_mul, div_mul_cancel₀ _ hH.ne']; ring
  have eS : tpSlope r = (tpHeight r - r) / tpZ r := rfl
  rw [eR, eS, lt_div_iff₀ z0, div_lt_iff₀ hH, div_lt_iff₀ z0, lt_div_iff₀ hH]
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩, ?_⟩
  have : tpHeight r - r ≤ (tpHeight r - r) / tpZ r := by
    rw [le_div_iff₀ z0]; nlinarith
  linarith

/-- **Before and after the corner contact** (lines 1846, 3179–3180). The whole section in
the plane of the tilted pentagon `tpPoly r` is the section `x + y + k z = h` with
`k = tpSlope r`, `h = tpHeight r`. There is a unique corner parameter `r_c`. For
`r₀ < r < r_c` the section is a pentagon, at `r_c` a pentagon with a corner at `(0,0,1)`, and
for `r_c < r ≤ r_max` a hexagon. -/
theorem tilted_pentagon_section_shapes :
    (∀ r (h0 : tpR0 < r) (h1 : r ≤ tpRmax),
      (tpPoly r (tp_range h0 h1).1 (tp_range h0 h1).2.1).wholeSection =
        planeSection ![1, 1, tpSlope r] (tpHeight r)) ∧
    ∃ rc : ℝ, tpR0 < rc ∧ rc ≤ tpRmax ∧ 0.4925 < rc ∧ rc < 0.4935 ∧
      (planeSection ![1, 1, tpSlope rc] (tpHeight rc)).extremePoints ℝ =
        Set.range (tiltedCornerVertices (tpHeight rc)) ∧
      Function.Injective (tiltedCornerVertices (tpHeight rc)) ∧
      (∀ r, tpR0 < r → r < rc →
        (planeSection ![1, 1, tpSlope r] (tpHeight r)).extremePoints ℝ =
          Set.range (pent11k (tpSlope r) (tpHeight r)) ∧
        Function.Injective (pent11k (tpSlope r) (tpHeight r))) ∧
      (∀ r, rc < r → r ≤ tpRmax →
        (planeSection ![1, 1, tpSlope r] (tpHeight r)).extremePoints ℝ =
          Set.range (hex11k (tpSlope r) (tpHeight r)) ∧
        Function.Injective (hex11k (tpSlope r) (tpHeight r))) := by
  refine ⟨fun r h0 h1 => ?_, ?_⟩
  · have hu : (![1, 1, tpSlope r] : Pt) ≠ 0 := fun h => by simpa using congrFun h 0
    apply wholeSection_of_vertices (by norm_num) _ hu
    intro j
    exact (tilted_pentagon_plane h0 h1 _ _ (subset_convexHull ℝ _ ⟨j, rfl⟩)).2
  obtain ⟨rc, ⟨rc0, rc1, he⟩, lo, hi, -⟩ := cornerContact
  have rc0' : tpR0 < rc := by linarith [tpR0_bounds.2]
  obtain ⟨r', r0', r1', lo', hi', sec, inj⟩ := tilted_pentagon_corner_section
  have hphi := phi_bounds
  have Gnn : ∀ r, tpR0 < r → r ≤ tpRmax → 0 ≤ tpG r := fun r h1 h2 => (tpG_pos h1 h2).le
  have zmono : ∀ x y, tpR0 < x → x < y → y ≤ tpRmax → tpZ x < tpZ y := by
    intro x y hx hxy hy
    apply Real.sqrt_lt_sqrt (Gnn x hx (by linarith))
    rw [tpG_eq, tpG_eq]
    have hp : 0 < phi := by linarith [hphi.1]
    have hp3 : 0 < phi ^ 3 := by positivity
    have : (phi - y) ^ 2 < (phi - x) ^ 2 := by nlinarith [tpRmax_bounds.2]
    nlinarith
  have Rmono : ∀ x y, 0 < x → x < y → y < 0.55 → ccRHS y < ccRHS x := by
    intro x y hx hxy hy
    unfold ccRHS
    have hdx : 0 < 2 * phi * (1 - x) := by nlinarith
    have hdy : 0 < 2 * phi * (1 - y) := by nlinarith
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hdx hdy]
    nlinarith
  -- The corner of `tilted_pentagon_corner_section` is the corner parameter `rc`.
  have hr' : r' = rc := by
    obtain ⟨_, _, _, _, _, mem, uniq⟩ := tilted_pentagon_corner_unique
    have m1 := (tilted_pentagon_corner_iff rc0' rc1).mpr he
    have m2 : (![0, 0, 1] : Pt) ∈ planeSection ![1, 1, tpSlope r'] (tpHeight r') := by
      have : (![0, 0, 1] : Pt) ∈
          (planeSection ![1, 1, tpSlope r'] (tpHeight r')).extremePoints ℝ := by
        rw [sec]; exact ⟨0, by simp [tiltedCornerVertices]⟩
      exact this.1
    rw [uniq r' r0' r1' m2, uniq rc rc0' rc1 m1]
  subst hr'
  refine ⟨_, r0', r1', lo', hi', sec, inj, fun r h0 h1 => ?_, fun r h0 h1 => ?_⟩
  · have h1' : r ≤ tpRmax := by linarith
    obtain ⟨H1, H2⟩ := tp_height_bounds h0 h1'
    have z := zmono r r' (by linarith) h1 r1'
    have R := Rmono r r' (by linarith [tpR0_bounds.1]) h1 (by linarith)
    have cmp := ((tp_slope_cmp h0 h1').1).mpr (by linarith)
    exact section_11k_pent H1 H2 cmp
  · have h0' : tpR0 < r := by linarith
    obtain ⟨H1, H2⟩ := tp_height_bounds h0' h1
    have z := zmono r' r r0' h0 h1
    have R := Rmono r' r (by linarith [tpR0_bounds.1]) h0 (by linarith [tpRmax_bounds.2])
    obtain ⟨-, c2, c3⟩ := tp_slope_cmp h0' h1
    exact section_11k_hex H1 H2 (c2.mpr (by linarith)) c3

/-! ### The parallel square and pentagon families (lines 851, 984) -/

/-- **Parallel square family sections** (line 851). The whole section in the plane of the
square `squarePoly t` is `2x + y − 2z = 5t/2 − 2`. It is a triangle for `t ≤ 2/5`, a
quadrilateral for `2/5 < t ≤ 4/5` and a hexagon for `4/5 < t ≤ 1`. The largest square
(`t = 1`) is centred at the centre of the cube. -/
theorem square_family_sections (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (squarePoly t ht).wholeSection = planeSection ![2, 1, -2] (5 * t / 2 - 2) ∧
    (t ≤ 2 / 5 → (squarePoly t ht).wholeSection.extremePoints ℝ = Set.range (triS (5 * t / 2)) ∧
      Function.Injective (triS (5 * t / 2))) ∧
    (2 / 5 < t → t ≤ 4 / 5 →
      (squarePoly t ht).wholeSection.extremePoints ℝ = Set.range (quadS (5 * t / 2)) ∧
      Function.Injective (quadS (5 * t / 2))) ∧
    (4 / 5 < t →
      (squarePoly t ht).wholeSection.extremePoints ℝ = Set.range (hexS (5 * t / 2)) ∧
      Function.Injective (hexS (5 * t / 2))) ∧
    (squarePoly 1 one_pos).c = ![1 / 2, 1 / 2, 1 / 2] := by
  have hu : (![2, 1, -2] : Pt) ≠ 0 := fun h => by simpa using congrFun h 1
  have plane : (squarePoly t ht).wholeSection = planeSection ![2, 1, -2] (5 * t / 2 - 2) := by
    rw [wholeSection_eq_planeSection _ hu (by simp [squarePoly, dot]; ring)
      (by simp [squarePoly, dot]; ring)]
    congr 1; simp [squarePoly, dot]; ring
  refine ⟨plane, fun h => ?_, fun h0 h1 => ?_, fun h => ?_, ?_⟩
  · rw [plane]; exact section_square_tri (by linarith) (by linarith)
  · rw [plane]; exact section_square_quad (by linarith) (by linarith)
  · rw [plane]; exact section_square_hex (by linarith) (by linarith)
  · funext i; fin_cases i <;> simp [squarePoly] <;> (try norm_num)

/-- **Parallel pentagon family sections** (line 984). The whole section in the plane of
`pentParPoly t` is `q x + y + z = 2tq` with `q = √(√5 − 2)`. It is a triangle for `t ≤ 1/2`
and a trapezoid for `1/2 < t ≤ 1`: two opposite sides are parallel and the other two are
not. In particular the largest pentagon (`t = 1`) lies in a trapezoidal section. -/
theorem pentagon_family_sections (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (pentParPoly t ht).wholeSection = planeSection ![pIq, 1, 1] (2 * t * pIq) ∧
    (t ≤ 1 / 2 →
      (pentParPoly t ht).wholeSection.extremePoints ℝ = Set.range (triP pIq (2 * t * pIq)) ∧
      Function.Injective (triP pIq (2 * t * pIq))) ∧
    (1 / 2 < t →
      (pentParPoly t ht).wholeSection.extremePoints ℝ = Set.range (trapP pIq (2 * t * pIq)) ∧
      Function.Injective (trapP pIq (2 * t * pIq)) ∧
      (trapP pIq (2 * t * pIq) 1 - trapP pIq (2 * t * pIq) 0 =
        ((2 * t * pIq - pIq) / (2 * t * pIq)) •
          (trapP pIq (2 * t * pIq) 2 - trapP pIq (2 * t * pIq) 3)) ∧
      cross (trapP pIq (2 * t * pIq) 2 - trapP pIq (2 * t * pIq) 1)
        (trapP pIq (2 * t * pIq) 0 - trapP pIq (2 * t * pIq) 3) ≠ 0) := by
  obtain ⟨q1, q2⟩ := pIq_bounds
  have hu : (![pIq, 1, 1] : Pt) ≠ 0 := fun h => by simpa using congrFun h 1
  have plane : (pentParPoly t ht).wholeSection = planeSection ![pIq, 1, 1] (2 * t * pIq) := by
    rw [wholeSection_eq_planeSection _ hu
      (by simp [pentParPoly, RegPoly.ofFrame, dot, pentA, pentB]; ring)
      (by simp [pentParPoly, RegPoly.ofFrame, dot, pentA, pentB])]
    congr 1; simp [pentParPoly, RegPoly.ofFrame, dot, pentC]; ring
  refine ⟨plane, fun h => ?_, fun h => ?_⟩
  · rw [plane]
    exact section_pent_tri (by linarith) (by positivity) (by nlinarith)
  · have e0 : pIq < 2 * t * pIq := by nlinarith
    have e1 : 2 * t * pIq < 1 := by nlinarith
    obtain ⟨ex, inj⟩ := section_pent_trap (by linarith : 0 < pIq) e0 e1
    have E : 0 < 2 * t * pIq := by positivity
    refine ⟨plane ▸ ex, inj, ?_, ?_⟩
    · funext i; fin_cases i <;> simp <;> field_simp <;> ring
    · intro h
      have := congrFun h 1
      simp [cross] at this
      linarith

/-! ### The octagon tilt through a main diagonal (line 2661) -/

private lemma octTilt1_vertex (j : ℤ) (i : Fin 3) :
    (octTiltPoly 1).vertex j i = (![1 / 2, 1 / 2, 1 / 2] : Pt) i +
      cos (RegPoly.angle 8 j + π / 8) *
        (![octTiltRadius 1 / √2, octTiltRadius 1 / √2, 0] : Pt) i +
      sin (RegPoly.angle 8 j + π / 8) *
        (![-(1 * (1 / (2 * cos (π / 8)))), 1 * (1 / (2 * cos (π / 8))),
          1 / (2 * cos (π / 8))] : Pt) i := by
  rw [octTiltPoly, RegPoly.ofFrame_vertex]; rfl

/-- **The rhombus section** (line 2661). At tilt `k = 1` the octagon plane
`x − y + 2(z − ½) = 0` contains the main diagonal from `(1,0,0)` to `(0,1,1)`. Its whole
cube section is the rhombus with corners `(1,0,0), (1,1,½), (0,1,1), (0,0,½)`: four equal
sides `√5/2` and diagonals `√3` and `√2`. All eight vertices of the octagon lie outside the
cube. -/
theorem octagon_tilt_rhombus :
    (octTiltPoly 1).wholeSection = planeSection ![1, -1, 2] 1 ∧
    (octTiltPoly 1).wholeSection.extremePoints ℝ = Set.range rhombusV ∧
    Function.Injective rhombusV ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ![1 - s, s, s] ∈ planeSection ![1, -1, 2] 1) ∧
    eDist (rhombusV 0) (rhombusV 2) = √3 ∧ eDist (rhombusV 1) (rhombusV 3) = √2 ∧
    eDist (rhombusV 0) (rhombusV 1) = √5 / 2 ∧ eDist (rhombusV 1) (rhombusV 2) = √5 / 2 ∧
    eDist (rhombusV 2) (rhombusV 3) = √5 / 2 ∧ eDist (rhombusV 3) (rhombusV 0) = √5 / 2 ∧
    ∀ j : ℤ, ¬ InCube ((octTiltPoly 1).vertex j) := by
  have hu : (![1, -1, 2] : Pt) ≠ 0 := fun h => by simpa using congrFun h 0
  have plane : (octTiltPoly 1).wholeSection = planeSection ![1, -1, 2] 1 := by
    apply wholeSection_of_vertices (by norm_num) _ hu
    intro j
    have := (octagon_tilt_geometry (k := 1) (by norm_num)).1 j
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at this ⊢
    linarith
  have s5 : √5 / 2 = √(5 / 4) := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨ex, inj⟩ := section_rhombus
  refine ⟨plane, plane ▸ ex, inj, fun s s0 s1 => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inCube_vec]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rw [dot_vec]; ring
  · simp [eDist, sqDist_vec]; norm_num
  · simp [eDist, sqDist_vec]; norm_num
  · simp [eDist, sqDist_vec, s5]; norm_num
  · simp [eDist, sqDist_vec, s5]; norm_num
  · simp [eDist, sqDist_vec, s5]; norm_num
  · simp [eDist, sqDist_vec, s5]; norm_num
  · -- Each vertex has a horizontal coordinate outside `[0, 1]`.
    intro j hc
    rw [(octTiltPoly 1).vertex_emod (by decide) j] at hc
    have hcases := oct_cases (j := j % ((8 : ℕ) : ℤ)) (by omega) (by omega)
    have c8 := c8_pos; have s8 := s8_pos
    obtain ⟨r1, r2⟩ := sqrt2_bounds
    obtain ⟨t1, t2⟩ := sqrt3_bounds
    have hR : octTiltRadius 1 / √2 * cos (π / 8) = √3 / (2 * √2) := by
      unfold octTiltRadius; norm_num; field_simp
    have hD : 1 / (2 * cos (π / 8)) * cos (π / 8) = 1 / 2 := by field_simp
    have hH0 : 0 < octTiltRadius 1 / √2 := by unfold octTiltRadius; positivity
    have hDs : 0 < 1 / (2 * cos (π / 8)) * sin (π / 8) := by positivity
    have hHs : 0 < octTiltRadius 1 / √2 * sin (π / 8) := by positivity
    have big : 1 / 2 < √3 / (2 * √2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have x0 := hc 0; have x1 := hc 1
    rw [octTilt1_vertex] at x0 x1
    rcases hcases with e | e | e | e | e | e | e | e <;> rw [e] at x0 x1 <;>
      simp only [octU0, octU1, octU2, octU3, octU4, octU5, octU6, octU7] at x0 x1 <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at x0 x1 <;>
      nlinarith [x0.1, x0.2, x1.1, x1.2]

/-! ### The alternating side ratio of the diagonal hexagons (line 1639) -/

private lemma sqrt_two_mul_sq {a : ℝ} (ha : 0 ≤ a) : √(2 * a ^ 2) = √2 * a := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha]

/-- **The diagonal hexagons** (line 1639). For `0 < t < 1` the section `x+y+z = 1+t` has
alternating sides `√2(1−t)` and `√2 t`. The ratio `t/(1−t)` of adjacent sides is continuous
and strictly increasing on `[0, ½]`, from `0` to `1`, and every ratio in `(0, 1]` occurs for
exactly one `t ∈ (0, ½]`. -/
theorem diagonal_hexagon_ratio :
    (∀ t : ℝ, 0 < t → t < 1 →
      eDist (diagonalHexVertices t 0) (diagonalHexVertices t 1) = √2 * (1 - t) ∧
      eDist (diagonalHexVertices t 1) (diagonalHexVertices t 2) = √2 * t ∧
      eDist (diagonalHexVertices t 2) (diagonalHexVertices t 3) = √2 * (1 - t) ∧
      eDist (diagonalHexVertices t 3) (diagonalHexVertices t 4) = √2 * t ∧
      eDist (diagonalHexVertices t 4) (diagonalHexVertices t 5) = √2 * (1 - t) ∧
      eDist (diagonalHexVertices t 5) (diagonalHexVertices t 0) = √2 * t) ∧
    ContinuousOn (fun t : ℝ => t / (1 - t)) (Set.Icc 0 (1 / 2)) ∧
    StrictMonoOn (fun t : ℝ => t / (1 - t)) (Set.Icc 0 (1 / 2)) ∧
    (0 : ℝ) / (1 - 0) = 0 ∧ (1 / 2 : ℝ) / (1 - 1 / 2) = 1 ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃! t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ (√2 * t) / (√2 * (1 - t)) = ρ := by
  refine ⟨fun t t0 t1 => ?_, ?_, ?_, by norm_num, by norm_num, fun ρ ρ0 ρ1 => ?_⟩
  · have a : 0 ≤ 1 - t := by linarith
    have hA : ∀ p q : Pt, sqDist p q = 2 * (1 - t) ^ 2 → eDist p q = √2 * (1 - t) := by
      intro p q h; unfold eDist; rw [h]; exact sqrt_two_mul_sq a
    have hB : ∀ p q : Pt, sqDist p q = 2 * t ^ 2 → eDist p q = √2 * t := by
      intro p q h; unfold eDist; rw [h]; exact sqrt_two_mul_sq t0.le
    refine ⟨hA _ _ ?_, hB _ _ ?_, hA _ _ ?_, hB _ _ ?_, hA _ _ ?_, hB _ _ ?_⟩ <;>
      simp [diagonalHexVertices, sqDist, dot] <;> ring
  · apply ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id)
    intro x hx; have := hx.2; simp; linarith
  · intro a ha b hb hab
    have h1 : 0 < 1 - a := by linarith [ha.2]
    have h2 : 0 < 1 - b := by linarith [hb.2]
    show a / (1 - a) < b / (1 - b)
    rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · have s2 : 0 < √2 := by positivity
    refine ⟨ρ / (1 + ρ), ⟨by positivity, ?_, ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [mul_div_mul_left _ _ s2.ne']; field_simp; ring
    · rintro t ⟨t0, t1, ht⟩
      rw [mul_div_mul_left _ _ s2.ne', div_eq_iff (by linarith)] at ht
      rw [eq_div_iff (by linarith)]; linarith

end NgonsOnCube
