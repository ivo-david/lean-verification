import NgonsOnCube.HeptagonClass
import NgonsOnCube.TiltedPentagon
import NgonsOnCube.OddContact

/-!
# Smaller claims

* `midpoints_regular` (line 160): the side midpoints of a regular `n`-gon form a regular
  `n`-gon with the same centre and circumradius `r = R cos(π/n)` (the apothem).
* `doubling_side` (line 332): apothem `a/(2 tan(π/n))`, so the doubled `2n`-gon with the same
  apothem has side `a tan(π/2n)/tan(π/n)`.
* `oct_tilt` (lines 3422–3433): the wall-contact equation
  `√(1+2k²)/√2 + k tan(π/8) = 1` has a strictly increasing left side for `k ≥ 0`, its
  solution is `k = cos(π/8) − ½`, and `R(k) = √(1+2k²)/(2 cos(π/8))` is then the circumradius
  of the tilted octagon.
* `cornerContact` (lines 3171–3178): in the tilted pentagon family, the corner-contact
  condition `z = 1 − r/(2φ(1−r))` has exactly one solution on `[r₀, r_max]`, with
  `0.4925 < r < 0.4935`, so `s = √2 r ≈ 0.697`.
-/

noncomputable section

open Real Set
open scoped Topology

namespace NgonsOnCube

/-! ### Apothem and midpoints -/

lemma eDist_center {n : ℕ} (P : RegPoly n) (j : ℤ) : eDist P.c (P.vertex j) = P.R := by
  have ha := P.a_sq; have hb := P.b_sq; have hab := P.ab
  have h := sin_sq_add_cos_sq (RegPoly.angle n j)
  have : sqDist P.c (P.vertex j) = P.R ^ 2 := by
    simp only [sqDist, dot, RegPoly.vertex, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at ha hb hab ⊢
    linear_combination cos (RegPoly.angle n j) ^ 2 * ha + sin (RegPoly.angle n j) ^ 2 * hb
      + 2 * cos (RegPoly.angle n j) * sin (RegPoly.angle n j) * hab + P.R ^ 2 * h
  unfold eDist; rw [this, Real.sqrt_sq P.R_pos.le]

lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < cos (π / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply cos_pos_of_mem_Ioo; constructor
  · have : 0 < π / n := by positivity
    linarith [pi_pos]
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]

/-- **The midpoints of the sides form a regular `n`-gon of circumradius `R cos(π/n)`**
(line 160). In particular the apothem is `R cos(π/n)` (`eDist_center`). -/
theorem midpoints_regular {n : ℕ} (hn : 3 ≤ n) (P : RegPoly n) :
    ∃ Q : RegPoly n, Q.c = P.c ∧ Q.R = P.R * cos (π / n) ∧
      ∀ j : ℤ, ∀ i : Fin 3, Q.vertex j i = (P.vertex j i + P.vertex (j + 1) i) / 2 := by
  have hc := cos_pi_div_pos hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨RegPoly.ofFrame n P.c (cos (π / n) • P.a) (cos (π / n) • P.b) (P.R * cos (π / n))
    (mul_pos P.R_pos hc) (by rw [dot_smul_smul, P.a_sq]; ring)
    (by rw [dot_smul_smul, P.b_sq]; ring) (by rw [dot_smul_smul, P.ab, mul_zero]) (π / n),
    rfl, rfl, fun j i => ?_⟩
  rw [RegPoly.ofFrame_vertex, RegPoly.vertex_apply, RegPoly.vertex_apply]
  have e : RegPoly.angle n (j + 1) = RegPoly.angle n j + 2 * (π / n) := by
    have h := RegPoly.angle_succ hn0 j
    calc
      RegPoly.angle n (j + 1) = RegPoly.angle n j + 2 * π / n := by linarith
      _ = RegPoly.angle n j + 2 * (π / n) := by ring
  rw [e]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [cos_add, sin_add, cos_two_mul, sin_two_mul]
  ring

/-! ### The doubling formula -/

/-- **Doubling** (line 332): the apothem of a regular `n`-gon of side `a = 2R sin(π/n)` is
`a/(2 tan(π/n))`, and a regular `2n`-gon with the same apothem has side
`a tan(π/2n)/tan(π/n)`. -/
theorem doubling_side {n : ℕ} (hn : 3 ≤ n) {R R' : ℝ}
    (h : R' * cos (π / (2 * n)) = R * cos (π / n)) :
    R * cos (π / n) = 2 * R * sin (π / n) / (2 * tan (π / n)) ∧
    2 * R' * sin (π / (2 * n)) = 2 * R * sin (π / n) * tan (π / (2 * n)) / tan (π / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := cos_pi_div_pos hn
  have hs : 0 < sin (π / n) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos])
  have hc2 : 0 < cos (π / (2 * n)) := by
    apply cos_pos_of_mem_Ioo; constructor
    · have : 0 < π / (2 * n) := by positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  have hR' : R' = R * cos (π / n) / cos (π / (2 * n)) := by
    exact (eq_div_iff hc2.ne').2 h
  refine ⟨by field_simp, ?_⟩
  rw [hR']; field_simp

/-! ### The octagon tilt -/

lemma tan_pi_div_eight : tan (π / 8) = √2 - 1 := by
  rw [tan_eq_sin_div_cos, c8_eq]
  have hs := s8_pos
  have h2 : (√2 + 1) * (√2 - 1) = 1 := by nlinarith [sqrt2_sq]
  field_simp; linarith

/-- **The tilt parameter of the octagon family** (lines 3422–3433). -/
theorem oct_tilt :
    √(1 + 2 * (cos (π / 8) - 1 / 2) ^ 2) / √2 + (cos (π / 8) - 1 / 2) * tan (π / 8) = 1 ∧
    √(1 + 2 * (cos (π / 8) - 1 / 2) ^ 2) / (2 * cos (π / 8)) = oct6R ∧
    StrictMonoOn (fun k : ℝ => √(1 + 2 * k ^ 2) / √2 + k * tan (π / 8)) (Set.Ici 0) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨s1, s2⟩ := s8_bounds
  have hs := s8_sq
  rw [tan_pi_div_eight]
  have hpos : 0 ≤ 1 - (cos (π / 8) - 1 / 2) * (√2 - 1) := by
    rw [c8_eq]; nlinarith
  have key : √(1 + 2 * (cos (π / 8) - 1 / 2) ^ 2) = √2 * (1 - (cos (π / 8) - 1 / 2) * (√2 - 1)) := by
    refine (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, sqrt2_sq, c8_eq]
    linear_combination (-2 * √2 * (√2 - 2) * (√2 + 1) ^ 2) * hs
      + ((√2 ^ 3 - 2 * √2 ^ 2 + 4 * √2 * sin (π / 8) - √2 + 4 * sin (π / 8) - 1) / 2) * r2
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; field_simp; ring
  · rw [key]
    have hc := c8_pos
    rw [div_eq_iff (by positivity)]
    unfold oct6R; rw [c8_eq]
    linear_combination (-2 * (√2 + 1) ^ 2) * hs + (-(√2 + 1) * (2 * sin (π / 8) - 1) / 2) * r2
  · intro k1 hk1 k2 hk2 hlt
    simp only [Set.mem_Ici] at hk1 hk2
    have e1 : √(1 + 2 * k1 ^ 2) < √(1 + 2 * k2 ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have e2 : k1 * (√2 - 1) < k2 * (√2 - 1) := mul_lt_mul_of_pos_right hlt (by linarith)
    have e3 : √(1 + 2 * k1 ^ 2) / √2 < √(1 + 2 * k2 ^ 2) / √2 := div_lt_div_of_pos_right e1 h2
    linarith

/-! ### The corner contact of the tilted pentagon -/

lemma phi_tight : 1.6180339 < phi ∧ phi < 1.618034 := by
  have h := sqrt5_sq; have h0 := Real.sqrt_nonneg 5
  have b1 : 2.2360678 < √5 := by nlinarith
  have b2 : √5 < 2.236068 := by nlinarith
  unfold phi; constructor <;> linarith

/-- The right side `1 − r/(2φ(1−r))` of the corner-contact condition. -/
def ccRHS (r : ℝ) : ℝ := 1 - r / (2 * phi * (1 - r))

lemma ccRHS_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 0.55) : 0 < ccRHS r := by
  have := phi_bounds
  unfold ccRHS
  have hd : 0 < 2 * phi * (1 - r) := by nlinarith
  have : r / (2 * phi * (1 - r)) < 1 := by rw [div_lt_one hd]; nlinarith
  linarith

/-- The polynomial form `G·D² − N²` with `D = 2φ(1−r)`, `N = D − r`; its sign is the sign of
`tpZ r − ccRHS r` on `[r₀, r_max]`. -/
def ccPoly (r : ℝ) : ℝ := tpG r * (2 * phi * (1 - r)) ^ 2 - (2 * phi * (1 - r) - r) ^ 2

lemma ccPoly_iff {r : ℝ} (h0 : 0 < r) (h1 : r < 0.55) (hG : 0 ≤ tpG r) :
    (tpZ r = ccRHS r ↔ ccPoly r = 0) ∧ (tpZ r < ccRHS r ↔ ccPoly r < 0) := by
  have := phi_bounds
  have hd : 0 < 2 * phi * (1 - r) := by nlinarith
  have hR := ccRHS_pos h0 h1
  have eR : ccRHS r = (2 * phi * (1 - r) - r) / (2 * phi * (1 - r)) := by
    rw [sub_div, div_self hd.ne']
    rfl
  have hN : 0 < 2 * phi * (1 - r) - r := by
    have : 0 < (2 * phi * (1 - r) - r) / (2 * phi * (1 - r)) := eR ▸ hR
    exact (div_pos_iff_of_pos_right hd).1 this
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ((x = y ↔ x ^ 2 = y ^ 2) ∧ (x < y ↔ x ^ 2 < y ^ 2)) :=
    fun x y hx hy => ⟨(pow_left_inj₀ hx hy two_ne_zero).symm,
      (pow_lt_pow_iff_left₀ hx hy two_ne_zero).symm⟩
  obtain ⟨k1, k2⟩ := key (tpZ r) (ccRHS r) (Real.sqrt_nonneg _) hR.le
  have hz : tpZ r ^ 2 = tpG r := Real.sq_sqrt hG
  have e2 : ccRHS r ^ 2 = (2 * phi * (1 - r) - r) ^ 2 / (2 * phi * (1 - r)) ^ 2 := by
    rw [eR, div_pow]
  rw [k1, k2, hz, e2, eq_div_iff (by positivity), lt_div_iff₀ (by positivity)]
  unfold ccPoly
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

lemma ccPoly_lo : ccPoly 0.4925 < 0 := by
  have hq := phi_sq
  obtain ⟨p1, p2⟩ := phi_tight
  unfold ccPoly; rw [tpG_eq]
  have e : phi ^ 3 * (3 - phi - (phi - 0.4925) ^ 2) * (2 * phi * (1 - 0.4925)) ^ 2
      - (2 * phi * (1 - 0.4925) - 0.4925) ^ 2
      = 840877359 * phi / 1280000000 - 6844708243 / 6400000000 := by
    linear_combination (-41209 * (160000 * phi ^ 5 + 162400 * phi ^ 4 - 118791 * phi ^ 3
      + 43609 * phi ^ 2 - 75182 * phi + 128427) / 6400000000) * hq
  rw [e]; linarith

lemma ccPoly_hi : 0 < ccPoly 0.4935 := by
  have hq := phi_sq
  obtain ⟨p1, p2⟩ := phi_tight
  unfold ccPoly; rw [tpG_eq]
  have e : phi ^ 3 * (3 - phi - (phi - 0.4935) ^ 2) * (2 * phi * (1 - 0.4935)) ^ 2
      - (2 * phi * (1 - 0.4935) - 0.4935) ^ 2
      = 535760710639 * phi / 800000000000 - 4239959025683 / 4000000000000 := by
    linear_combination (-1026169 * (4000000 * phi ^ 5 + 4052000 * phi ^ 4 - 2973831 * phi ^ 3
      + 1078169 * phi ^ 2 - 1895662 * phi + 3182507) / 4000000000000) * hq
  rw [e]; linarith

/-- **The corner contact** (lines 3171–3178): exactly one `r ∈ [r₀, r_max]` satisfies
`z(r) = 1 − r/(2φ(1−r))`, and it lies in `(0.4925, 0.4935)`, so `s = √2 r ≈ 0.697`. -/
theorem cornerContact :
    ∃ r : ℝ, (tpR0 ≤ r ∧ r ≤ tpRmax ∧ tpZ r = ccRHS r) ∧ 0.4925 < r ∧ r < 0.4935 ∧
      ∀ r' : ℝ, tpR0 ≤ r' → r' ≤ tpRmax → tpZ r' = ccRHS r' → r' = r := by
  obtain ⟨a1, a2⟩ := tpR0_bounds
  obtain ⟨m1, m2⟩ := tpRmax_bounds
  have Gnn : ∀ r, tpR0 < r → r ≤ tpRmax → 0 ≤ tpG r := fun r h1 h2 => (tpG_pos h1 h2).le
  -- existence by the intermediate value theorem on the polynomial form
  have hcont : ContinuousOn ccPoly (Set.Icc 0.4925 0.4935) := by
    unfold ccPoly tpG; fun_prop
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc (0.4925 : ℝ) 0.4935, ccPoly r = 0 :=
    intermediate_value_Icc (by norm_num) hcont ⟨ccPoly_lo.le, ccPoly_hi.le⟩
  obtain ⟨hr1, hr2⟩ := hr
  have hlo : (0.4925 : ℝ) < r := by
    rcases hr1.eq_or_lt with h | h
    · rw [← h] at hr0; exact absurd hr0 ccPoly_lo.ne
    · exact h
  have hhi : r < (0.4935 : ℝ) := by
    rcases hr2.eq_or_lt with h | h
    · rw [h] at hr0; exact absurd hr0 ccPoly_hi.ne'
    · exact h
  have hrr : tpZ r = ccRHS r :=
    ((ccPoly_iff (by linarith) (by linarith) (Gnn r (by linarith) (by linarith))).1.2 hr0)
  refine ⟨r, ⟨by linarith, by linarith, hrr⟩, hlo, hhi, ?_⟩
  -- uniqueness: z increases and the right side decreases
  have hphi := phi_bounds
  have zmono : ∀ x y, tpR0 ≤ x → x < y → y ≤ tpRmax → tpZ x < tpZ y := by
    intro x y hx hxy hy
    have hGx : 0 ≤ tpG x := by
      rcases hx.eq_or_lt with h | h
      · rw [← h, tpG_eq]; have := tpU_sq; unfold tpR0
        rw [show phi - (phi - tpU) = tpU by ring, this]; simp
      · exact Gnn x h (by linarith)
    apply Real.sqrt_lt_sqrt hGx
    rw [tpG_eq, tpG_eq]
    have hp : 0 < phi := by linarith [hphi.1]
    have hp3 : 0 < phi ^ 3 := by positivity
    have : (phi - y) ^ 2 < (phi - x) ^ 2 := by nlinarith
    nlinarith
  have Rmono : ∀ x y, 0 < x → x < y → y < 0.55 → ccRHS y < ccRHS x := by
    intro x y hx hxy hy
    unfold ccRHS
    have hdx : 0 < 2 * phi * (1 - x) := by nlinarith
    have hdy : 0 < 2 * phi * (1 - y) := by nlinarith
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hdx hdy]
    nlinarith
  intro r' h1 h2 h3
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := zmono r' r h1 h (by linarith)
    have := Rmono r' r (by linarith) h (by linarith)
    linarith
  · have := zmono r r' (by linarith) h h2
    have := Rmono r r' (by linarith) h (by linarith)
    linarith

/-! ### Whole sections and doubling -/

/-- The whole closed cube section by `dot normal p = h`. -/
def planeSection (normal : Pt) (h : ℝ) : Set Pt := {p | InCube p ∧ dot normal p = h}

/-- The filled-in polygon, including its sides and interior. -/
def RegPoly.filled {n : ℕ} (P : RegPoly n) : Set Pt := convexHull ℝ (Set.range P.vertex)

private lemma dot_linear (u : Pt) : IsLinearMap ℝ (dot u) := by
  constructor
  · intros; simp [dot]; ring
  · intros; simp [dot, mul_assoc]; ring

private lemma cube_eq_Icc : {p : Pt | InCube p} = Set.Icc 0 1 := by
  ext x
  change (∀ i, 0 ≤ x i ∧ x i ≤ 1) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)
  exact forall_and

private lemma planeSection_eq (u : Pt) (h : ℝ) :
    planeSection u h = Set.Icc 0 1 ∩ {p | dot u p = h} := by
  rw [← cube_eq_Icc]; rfl

lemma convex_planeSection (u : Pt) (h : ℝ) : Convex ℝ (planeSection u h) := by
  rw [planeSection_eq]
  exact (convex_Icc _ _).inter (convex_hyperplane (dot_linear u) h)

lemma compact_planeSection (u : Pt) (h : ℝ) : IsCompact (planeSection u h) := by
  rw [planeSection_eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by unfold dot; fun_prop) continuous_const)

/-- A point with two strictly interior coordinates can be perturbed in both
directions in the section, so it is not an extreme point. -/
lemma planeSection_extreme_two_walls {u p : Pt} {h : ℝ}
    (hp : p ∈ (planeSection u h).extremePoints ℝ) :
    ∃ i j : Fin 3, i ≠ j ∧ Lv (p i) ∧ Lv (p j) := by
  classical
  obtain ⟨⟨hc, hs⟩, he⟩ := mem_extremePoints_iff_left.mp hp
  by_contra H
  push Not at H
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ ¬ Lv (p i) ∧ ¬ Lv (p j) := by
    by_cases h0 : Lv (p 0) <;> by_cases h1 : Lv (p 1) <;> by_cases h2 : Lv (p 2)
    all_goals first
      | exact absurd h1 (H 0 1 (by decide) h0)
      | exact absurd h2 (H 0 2 (by decide) h0)
      | exact absurd h2 (H 1 2 (by decide) h1)
      | exact ⟨0, 1, by decide, h0, h1⟩
      | exact ⟨0, 2, by decide, h0, h2⟩
      | exact ⟨1, 2, by decide, h1, h2⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hpair
  have hi' : 0 < p i ∧ p i < 1 := ⟨lt_of_le_of_ne (hc i).1 (fun e => hi (Or.inl e.symm)),
    lt_of_le_of_ne (hc i).2 (fun e => hi (Or.inr e))⟩
  have hj' : 0 < p j ∧ p j < 1 := ⟨lt_of_le_of_ne (hc j).1 (fun e => hj (Or.inl e.symm)),
    lt_of_le_of_ne (hc j).2 (fun e => hj (Or.inr e))⟩
  let di := if u i = 0 ∧ u j = 0 then 1 else u j
  let dj := -u i
  let d : Pt := fun k => if k = i then di else if k = j then dj else 0
  have ne : d ≠ 0 := by
    intro e
    have ei := congrFun e i; have ej := congrFun e j
    simp [d, hij.symm, dj] at ei ej
    simp [di, ej] at ei
    split at ei <;> simp_all
  have orth : dot u d = 0 := by
    have key : dot u d = u i * di + u j * dj := by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        first | contradiction | (simp [dot, d] <;> ring)
    rw [key]
    simp only [di, dj]
    split
    · rename_i hz; rw [hz.1]; ring
    · ring
  let m := min (min (p i) (1-p i)) (min (p j) (1-p j))
  have hm : 0 < m := lt_min (lt_min hi'.1 (sub_pos.mpr hi'.2)) (lt_min hj'.1 (sub_pos.mpr hj'.2))
  let e := m / (1 + |di| + |dj|)
  have he0 : 0 < e := by dsimp [e]; positivity
  have hedi : e * |di| ≤ m := by
    dsimp [e]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg di, abs_nonneg dj]
  have hedj : e * |dj| ≤ m := by
    dsimp [e]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg di, abs_nonneg dj]
  have hdi : -m ≤ e * di ∧ e * di ≤ m := by
    rw [← abs_of_pos he0, ← abs_mul, abs_le] at hedi
    exact hedi
  have hdj : -m ≤ e * dj ∧ e * dj ≤ m := by
    rw [← abs_of_pos he0, ← abs_mul, abs_le] at hedj
    exact hedj
  have mi : m ≤ p i ∧ m ≤ 1-p i := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _)⟩
  have mj : m ≤ p j ∧ m ≤ 1-p j := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  let x := p + e • d
  let y := p - e • d
  have cx : InCube x := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [x, d]; constructor <;> linarith [mi.1, mi.2, hdi.1, hdi.2]
    rcases eq_or_ne k j with rfl | hkj
    · simp [x, d, hki]; constructor <;> linarith [mj.1, mj.2, hdj.1, hdj.2]
    · simpa [x, d, hki, hkj] using hc k
  have cy : InCube y := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [y, d]; constructor <;> linarith [mi.1, mi.2, hdi.1, hdi.2]
    rcases eq_or_ne k j with rfl | hkj
    · simp [y, d, hki]; constructor <;> linarith [mj.1, mj.2, hdj.1, hdj.2]
    · simpa [y, d, hki, hkj] using hc k
  have xp : x ∈ planeSection u h := ⟨cx, by
    dsimp [x]; rw [(dot_linear u).map_add, (dot_linear u).map_smul, orth, smul_zero, add_zero, hs]⟩
  have yp : y ∈ planeSection u h := ⟨cy, by
    dsimp [y]; rw [sub_eq_add_neg, (dot_linear u).map_add, ← neg_smul,
      (dot_linear u).map_smul, orth, smul_zero, add_zero, hs]⟩
  have hx : x = p := he x xp y yp ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
    funext k; simp [x, y]; ring⟩
  have hz : e • d = 0 := add_left_cancel (hx.trans (add_zero p).symm)
  exact (smul_ne_zero he0.ne' ne) hz

private lemma section_eq_hull_of_extremes {n : ℕ} (hn : 0 < n) (P : RegPoly n)
    (u : Pt) (h : ℝ) (hv : ∀ j, P.vertex j ∈ planeSection u h)
    (he : (planeSection u h).extremePoints ℝ ⊆ Set.range P.vertex) :
    planeSection u h = P.filled := by
  have finite : (Set.range P.vertex).Finite := by
    have e : Set.range P.vertex = Set.range (fun j : Fin n => P.vertex j.val) := by
      ext x; constructor
      · rintro ⟨j, rfl⟩
        have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
        have hlo := Int.emod_nonneg j hnZ.ne'
        have hhi := Int.emod_lt_of_pos j hnZ
        let k : Fin n := ⟨(j % n).toNat, by omega⟩
        refine ⟨k, ?_⟩
        have hk : (k.val : ℤ) = j % n := by change ((j % n).toNat : ℤ) = _; omega
        exact (congrArg P.vertex hk).trans (P.vertex_emod hn.ne' j).symm
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    rw [e]; exact Set.finite_range _
  refine (?_ : planeSection u h ⊆ P.filled).antisymm
    (convexHull_min (Set.range_subset_iff.mpr hv) (convex_planeSection u h))
  rw [← closure_convexHull_extremePoints (compact_planeSection u h) (convex_planeSection u h)]
  exact closure_minimal (convexHull_mono he) (finite.isClosed_convexHull ℝ)

/-- The whole section `x+y+z=k` is the triangle through the three axis intercepts. -/
theorem triangle_whole_section (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    planeSection 1 k = (triangleSection k hk).filled := by
  obtain ⟨v0,v1,v2⟩ := triangleSection_vertex k hk
  have vins := triangleSection_inscribed k hk hk1
  refine section_eq_hull_of_extremes (by decide) _ _ _ ?_ ?_
  · intro j
    refine ⟨inCube_of_onSurface (vins.1 j), ?_⟩
    rw [(triangleSection k hk).vertex_emod (by decide) j]
    change dot 1 ((triangleSection k hk).vertex (j % 3)) = k
    have alternatives : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases alternatives with e | e | e <;> rw [e]
    · simp [v0, dot]
    · simp [v1, dot]
    · simp [v2, dot]
  · intro p hp
    obtain ⟨i,j,hij,hi,hj⟩ := planeSection_extreme_two_walls hp
    obtain ⟨hc, hs⟩ := hp.1
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp [dot] at hs
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | contradiction | (
        rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        first | (refine ⟨0, ?_⟩; rw [v0]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨1, ?_⟩; rw [v1]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨2, ?_⟩; rw [v2]; funext i; fin_cases i <;> simp <;> linarith)
              | linarith)

/-- The whole section `x+y+z=3/2` is the regular hexagon through the six edge midpoints. -/
theorem hexagon_whole_section : planeSection 1 (3/2) =
    (hexagonSection (1/2) (by norm_num)).filled := by
  let P := hexagonSection (1/2) (by norm_num)
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := hexagonSection_vertex (1/2) (by norm_num)
  change planeSection 1 (3/2) = P.filled
  have vins := hexagonSection_inscribed (1/2) (by norm_num) (by norm_num)
  refine section_eq_hull_of_extremes (by decide) _ _ _ ?_ ?_
  · intro j
    refine ⟨inCube_of_onSurface (vins.1 j), ?_⟩
    rw [P.vertex_emod (by decide) j]
    change dot 1 (P.vertex (j % 6)) = 3/2
    have alternatives : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
    change P.vertex 0 = _ at v0; change P.vertex 1 = _ at v1; change P.vertex 2 = _ at v2
    change P.vertex 3 = _ at v3; change P.vertex 4 = _ at v4; change P.vertex 5 = _ at v5
    rcases alternatives with e | e | e | e | e | e <;> rw [e] <;> norm_num [v0,v1,v2,v3,v4,v5,dot]
  · intro p hp
    obtain ⟨i,j,hij,hi,hj⟩ := planeSection_extreme_two_walls hp
    obtain ⟨hc, hs⟩ := hp.1
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp [dot] at hs
    change P.vertex 0 = _ at v0; change P.vertex 1 = _ at v1; change P.vertex 2 = _ at v2
    change P.vertex 3 = _ at v3; change P.vertex 4 = _ at v4; change P.vertex 5 = _ at v5
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | contradiction | (
        rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        first | linarith
              | (refine ⟨0, ?_⟩; rw [v0]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨1, ?_⟩; rw [v1]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨2, ?_⟩; rw [v2]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨3, ?_⟩; rw [v3]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨4, ?_⟩; rw [v4]; funext i; fin_cases i <;> simp <;> linarith)
              | (refine ⟨5, ?_⟩; rw [v5]; funext i; fin_cases i <;> simp <;> linarith))

/-- Every other edge of `Q` is carried by a side of `P`. Both endpoints
are strictly inside that side, and `Q` has the same centre and apothem. -/
def IsDoubling {n : ℕ} (P : RegPoly n) (Q : RegPoly (2*n)) : Prop :=
  Q.c = P.c ∧ Q.R * cos (π / (2*n)) = P.R * cos (π / n) ∧
    ∀ j : ℤ, Q.vertex (2*j) ∈ openSegment ℝ (P.vertex j) (P.vertex (j+1)) ∧
      Q.vertex (2*j+1) ∈ openSegment ℝ (P.vertex j) (P.vertex (j+1))

/-- The geometric doubling operation works for every regular polygon. -/
theorem exists_doubling {n : ℕ} (hn : 3 ≤ n) (P : RegPoly n) :
    ∃ Q : RegPoly (2*n), IsDoubling P Q ∧
      Q.side = P.side * tan (π / (2*n)) / tan (π / n) := by
  let δ : ℝ := π / (2*n)
  let D : ℝ := π / n
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : D = 2*δ := by dsimp [D, δ]; ring
  have hDπ : D < π/2 := by dsimp [D]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have cs : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have cD : 0 < cos D := cos_pi_div_pos hn
  have sδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ (by linarith [pi_pos])
  have sD : sin δ < sin D := strictMonoOn_sin ⟨by linarith [pi_pos], by linarith⟩
    ⟨by linarith [pi_pos], hDπ.le⟩ (by linarith)
  let r := cos D / cos δ
  have r0 : 0 < r := div_pos cD cs
  have rcos : r * cos δ = cos D := div_mul_cancel₀ _ cs.ne'
  have r1 : r ≤ 1 := (div_le_one cs).mpr (cos_le_cos_of_nonneg_of_le_pi hδ.le
    (by linarith [pi_pos]) (by linarith))
  let t : ℝ := (1 - r * sin δ / sin D) / 2
  have dpos : 0 < sin D := sδ.trans sD
  have hrδ : r * sin δ < sin D := (mul_le_of_le_one_left sδ.le r1).trans_lt sD
  have ht : 0 < t ∧ 0 < 1-t := by
    have h := (div_lt_one dpos).mpr hrδ
    have h0 : 0 ≤ r * sin δ / sin D := by positivity
    dsimp [t]; constructor <;> linarith
  have rsin : (1-2*t) * sin D = r * sin δ := by
    dsimp [t]; field_simp; ring
  let Q := RegPoly.ofFrame (2*n) P.c (r • P.a) (r • P.b) (r * P.R)
    (mul_pos r0 P.R_pos) (by rw [dot_smul_smul, P.a_sq]; ring)
    (by rw [dot_smul_smul, P.b_sq]; ring) (by rw [dot_smul_smul, P.ab, mul_zero]) δ
  have hR : Q.R * cos (π/(2*n)) = P.R * cos (π/n) := by
    change (r * P.R) * cos δ = P.R * cos D
    linear_combination P.R * rcos
  have qside := (doubling_side hn hR).2
  have n2 : ((2*n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  refine ⟨Q, ⟨rfl, hR, ?_⟩, ?_⟩
  · intro j
    let θ := RegPoly.angle n j + D
    have a0 : RegPoly.angle n j = θ - D := by dsimp [θ]; ring
    have a1 : RegPoly.angle n (j+1) = θ + D := by
      have h := RegPoly.angle_succ (by omega : n ≠ 0) j
      calc
        _ = RegPoly.angle n j + 2 * π / n := by linarith
        _ = _ := by dsimp [θ, D]; ring
    have b0 : RegPoly.angle (2*n) (2*j) + δ = θ - δ := by
      dsimp [θ, RegPoly.angle, D, δ]; push_cast; field_simp <;> ring
    have b1 : RegPoly.angle (2*n) (2*j+1) + δ = θ + δ := by
      dsimp [θ, RegPoly.angle, D, δ]; push_cast; field_simp <;> ring
    constructor
    · refine ⟨1-t, t, ht.2, ht.1, by ring, ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RegPoly.vertex_apply]
      change (1-t) * _ + t * _ = Q.vertex (2*j) i
      rw [show Q.vertex (2*j) i = P.c i + cos (θ-δ) * (r * P.a i) +
          sin (θ-δ) * (r * P.b i) by
        simp only [Q, RegPoly.ofFrame_vertex, b0, Pi.smul_apply, smul_eq_mul]]
      rw [a0, a1, cos_sub θ D, sin_sub θ D, cos_add θ D, sin_add θ D, cos_sub θ δ, sin_sub θ δ]
      linear_combination -(cos θ * P.a i + sin θ * P.b i) * rcos
        + (sin θ * P.a i - cos θ * P.b i) * rsin
    · refine ⟨t, 1-t, ht.1, ht.2, by ring, ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RegPoly.vertex_apply]
      change t * _ + (1-t) * _ = Q.vertex (2*j+1) i
      rw [show Q.vertex (2*j+1) i = P.c i + cos (θ+δ) * (r * P.a i) +
          sin (θ+δ) * (r * P.b i) by
        simp only [Q, RegPoly.ofFrame_vertex, b1, Pi.smul_apply, smul_eq_mul]]
      rw [a0, a1, cos_sub θ D, sin_sub θ D, cos_add θ D, sin_add θ D, cos_add θ δ, sin_add θ δ]
      linear_combination -(cos θ * P.a i + sin θ * P.b i) * rcos
        - (sin θ * P.a i - cos θ * P.b i) * rsin
  · simpa only [RegPoly.side, n2] using qside

private lemma onFace_of_openSegment {x y z : Pt} {f : Face} (hx : InCube x) (hy : InCube y)
    (hz : z ∈ openSegment ℝ x y) : OnFace f z ↔ OnFace f x ∧ OnFace f y := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hz : InCube (a • x + b • y) := by
    change a • x + b • y ∈ {p : Pt | InCube p}
    rw [cube_eq_Icc]
    exact convex_Icc (0 : Pt) 1 (by simpa [← cube_eq_Icc] using hx)
      (by simpa [← cube_eq_Icc] using hy) ha.le hb.le hab
  have hxi := hx f.axis; have hyi := hy f.axis
  simp only [OnFace, hx, hy, hz, true_and, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have lev := face_level_cases f
  rcases lev with h | h <;> rw [h] <;> constructor
  · intro e; constructor <;> nlinarith [mul_nonneg ha.le hxi.1, mul_nonneg hb.le hyi.1]
  · rintro ⟨a',b'⟩; rw [a',b']; ring
  · intro e; constructor <;>
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxi.2), mul_nonneg hb.le (sub_nonneg.mpr hyi.2)]
  · rintro ⟨a',b'⟩; rw [a',b']; linarith

/-- A doubled polygon is inscribed whenever each original side is carried by
a cube face and the original polygon is nontrivially inscribed. -/
theorem doubling_preserves_inscription {n : ℕ} {P : RegPoly n} {Q : RegPoly (2*n)}
    (h : IsDoubling P Q) (hP : Inscribed P)
    (hedge : ∀ j, ∃ f, OnFace f (P.vertex j) ∧ OnFace f (P.vertex (j+1))) : Inscribed Q := by
  let on (f : Face) (j : ℤ) (z : Pt) (hz : z ∈ openSegment ℝ (P.vertex j) (P.vertex (j+1))) :=
    onFace_of_openSegment (f := f) (inCube_of_onSurface (hP.1 j))
      (inCube_of_onSurface (hP.1 (j+1))) hz
  refine ⟨?_, ?_⟩
  · intro m
    let j := m / 2
    obtain ⟨f, hf⟩ := hedge j
    have h' : m = 2*j ∨ m = 2*j+1 := by dsimp [j]; omega
    rcases h' with e | e
    · rw [e]; exact ⟨f, (on f j _ (h.2.2 j).1).2 hf⟩
    · rw [e]; exact ⟨f, (on f j _ (h.2.2 j).2).2 hf⟩
  · rintro ⟨f, hf⟩
    exact hP.2 ⟨f, fun j => ((on f j _ (h.2.2 j).1).1 (hf (2*j))).1⟩

/-- A face carrying a polygon side and cutting its plane in a line. -/
def SideOnFace {n : ℕ} (P : RegPoly n) (j : ℤ) (f : Face) : Prop :=
  OnFace f (P.vertex j) ∧ OnFace f (P.vertex (j+1)) ∧
    ¬ (P.a f.axis = 0 ∧ P.b f.axis = 0)

private lemma dot_frame {n : ℕ} (P : RegPoly n) (u : Pt) (x y : ℝ) :
    dot u (P.c + x • P.a + y • P.b) = dot u P.c + x * dot u P.a + y * dot u P.b := by
  simp only [(dot_linear u).map_add, (dot_linear u).map_smul, smul_eq_mul]

private lemma section_frame {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled) : dot u P.c = h ∧ dot u P.a = 0 ∧ dot u P.b = 0 := by
  have hv (j : ℤ) : dot u P.c + cos (RegPoly.angle n j) * dot u P.a +
      sin (RegPoly.angle n j) * dot u P.b = h := by
    have hp : P.vertex j ∈ planeSection u h := hP ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
    exact (dot_frame P u _ _).symm.trans hp.2
  let α := 2 * π / (n : ℝ)
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < α ∧ α < π := by
    constructor
    · dsimp [α]; positivity
    · dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hc : cos α < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (0 : ℝ)) hα.2.le hα.1
  have v0 := hv 0; have v1 := hv 1; have vm := hv (-1)
  simp only [angle_zero, cos_zero, sin_zero, zero_mul, one_mul, add_zero] at v0
  rw [show RegPoly.angle n 1 = α by simp [RegPoly.angle, α]] at v1
  rw [show RegPoly.angle n (-1) = -α by simp [RegPoly.angle, α, neg_div], cos_neg, sin_neg] at vm
  have hb : dot u P.b = 0 := by
    apply (mul_eq_zero.mp (show sin α * dot u P.b = 0 by linarith)).resolve_left hs.ne'
  have ha : dot u P.a = 0 := by
    apply (mul_eq_zero.mp (show (cos α-1) * dot u P.a = 0 by rw [hb] at v1; linarith)).resolve_left
    linarith
  exact ⟨by linarith, ha, hb⟩

set_option maxHeartbeats 500000 in
/-- Every side of a regular whole section lies in a cube face whose coordinate
varies in the cutting plane. This includes sections in the plane of a cube face. -/
theorem section_side_on_face {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled) (j : ℤ) : ∃ f, SideOnFace P j f := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hn' : 0 < n := by omega
  obtain ⟨hc, ha, hb⟩ := section_frame hn hP
  have cube (k : ℤ) : InCube (P.vertex k) := by
    have hp : P.vertex k ∈ planeSection u h := hP ▸ subset_convexHull ℝ _ ⟨k, rfl⟩
    exact hp.1
  let θ := RegPoly.angle n j + π/n
  let d := π/(n : ℝ)
  let p (t : ℝ) : Pt := P.c + ((cos d+t)*cos θ) • P.a + ((cos d+t)*sin θ) • P.b
  have hmid : p 0 = (1/2 : ℝ) • P.vertex j + (1/2 : ℝ) • P.vertex (j+1) := by
    funext i
    have e0 : RegPoly.angle n j = θ-d := by dsimp [θ,d]; ring
    have e1 : RegPoly.angle n (j+1) = θ+d := by
      have e := RegPoly.angle_succ hn0 j
      calc
        _ = RegPoly.angle n j + 2*π/n := by linarith
        _ = _ := by dsimp [θ,d]; ring
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, RegPoly.vertex_apply]
    rw [e0, e1, cos_sub θ d, sin_sub θ d, cos_add θ d, sin_add θ d]
    ring
  have seg : p 0 ∈ openSegment ℝ (P.vertex j) (P.vertex (j+1)) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, hmid.symm⟩
  by_contra H
  push Not at H
  have hbox (i : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ p t i ∧ p t i ≤ 1 := by
    by_cases hz : P.a i = 0 ∧ P.b i = 0
    · filter_upwards [] with t
      simpa [p, hz.1, hz.2, RegPoly.vertex_apply] using cube j i
    · have hmidCube : InCube (p 0) := by
        rw [hmid]
        intro l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor <;> linarith [(cube j l).1, (cube j l).2, (cube (j+1) l).1, (cube (j+1) l).2]
      have interior : 0 < p 0 i ∧ p 0 i < 1 := by
        have boundary (top : Bool) : p 0 i ≠ (Face.mk i top).level := by
          intro e
          exact H ⟨i,top⟩ ⟨((onFace_of_openSegment (cube j) (cube (j+1)) seg).1 ⟨hmidCube, e⟩).1,
            ((onFace_of_openSegment (cube j) (cube (j+1)) seg).1 ⟨hmidCube, e⟩).2, hz⟩
        exact ⟨lt_of_le_of_ne (hmidCube i).1 (by simpa [Face.level, ne_comm] using boundary false),
          lt_of_le_of_ne (hmidCube i).2 (by simpa [Face.level] using boundary true)⟩
      have c : Continuous (fun t => p t i) := by
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
      have ev := c.continuousAt (x := (0 : ℝ)).eventually_mem (Ioo_mem_nhds interior.1 interior.2)
      filter_upwards [ev] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
  have ev : ∀ᶠ t : ℝ in 𝓝 0, InCube (p t) := Filter.eventually_all.mpr hbox
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ev
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hp : p t ∈ planeSection u h := by
    refine ⟨he (show t ∈ Metric.ball 0 ε from ?_), ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith
    · simp [p, dot_frame, ha, hb, hc]
  let w : Pt := cos θ • P.a + sin θ • P.b
  have proj (x y : ℝ) : dot w (P.c + x • P.a + y • P.b) =
      dot w P.c + P.R^2 * (cos θ*x + sin θ*y) := by
    rw [dot_frame]
    have ha' : dot w P.a = cos θ * P.R^2 := by
      rw [dot_comm, show w = _ by rfl, (dot_linear P.a).map_add,
        (dot_linear P.a).map_smul, (dot_linear P.a).map_smul, P.a_sq, P.ab]
      simp
    have hb' : dot w P.b = sin θ * P.R^2 := by
      have hba : dot P.b P.a = 0 := by rw [dot_comm, P.ab]
      rw [dot_comm, show w = _ by rfl, (dot_linear P.b).map_add,
        (dot_linear P.b).map_smul, (dot_linear P.b).map_smul, P.b_sq, hba]
      simp
    rw [ha',hb']; ring
  have hbound : P.filled ⊆ {q | dot w q ≤ dot w P.c + P.R^2 * cos d} := by
    apply convexHull_min _ (convex_halfSpace_le (dot_linear w) _)
    rintro _ ⟨k, rfl⟩
    change dot w (P.c + cos (RegPoly.angle n k) • P.a + sin (RegPoly.angle n k) • P.b) ≤ _
    rw [proj, show cos θ * cos (RegPoly.angle n k) + sin θ * sin (RegPoly.angle n k) =
      cos (RegPoly.angle n k - θ) by rw [cos_sub]; ring]
    have eq : RegPoly.angle n k - θ = 2*π*((k : ℝ)-j-1/2)/n := by
      dsimp [θ, RegPoly.angle]; ring
    rw [eq]
    gcongr
    apply cos_le_of_half hn' (k := k-j-1)
    push_cast; ring
  have hbnd := hbound (hP ▸ hp)
  change dot w (p t) ≤ _ at hbnd
  simp only [p, proj] at hbnd
  have eo : cos θ * ((cos d+t)*cos θ) + sin θ * ((cos d+t)*sin θ) = cos d+t := by
    linear_combination (cos d+t) * sin_sq_add_cos_sq θ
  rw [eo] at hbnd
  nlinarith [mul_pos (sq_pos_of_pos P.R_pos) ht]

private def edgeAngle (n : ℕ) (j : ℤ) : ℝ := RegPoly.angle n j + π/n

private lemma side_face_row {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {j : ℤ} {f : Face}
    (hf : SideOnFace P j f) :
    ∃ r : ℝ, r ≠ 0 ∧ P.a f.axis = r * cos (edgeAngle n j) ∧
      P.b f.axis = r * sin (edgeAngle n j) ∧ f.level = P.c f.axis + r * cos (π/n) := by
  let θ := edgeAngle n j
  let δ := π / (n : ℝ)
  let a := P.a f.axis
  let b := P.b f.axis
  let c := P.c f.axis
  let r := a * cos θ + b * sin θ
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi (by dsimp [δ]; positivity) (by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos])
  have e0 : RegPoly.angle n j = θ-δ := by dsimp [θ,edgeAngle,δ]; ring
  have e1 : RegPoly.angle n (j+1) = θ+δ := by
    have h := RegPoly.angle_succ (by omega : n ≠ 0) j
    calc
      _ = RegPoly.angle n j + 2*π/n := by linarith
      _ = _ := by dsimp [θ,edgeAngle,δ]; ring
  have v0 := hf.1.2; have v1 := hf.2.1.2
  rw [RegPoly.vertex_apply, e0, cos_sub θ δ, sin_sub θ δ] at v0
  rw [RegPoly.vertex_apply, e1, cos_add θ δ, sin_add θ δ] at v1
  have tangent : -a * sin θ + b * cos θ = 0 :=
    (mul_eq_zero.mp (show sin δ * (-a * sin θ + b * cos θ) = 0 by
      dsimp [a,b]; linear_combination (v1-v0)/2)).resolve_left hs.ne'
  have a' : a = r * cos θ := by
    dsimp [r]; linear_combination -a * sin_sq_add_cos_sq θ - sin θ * tangent
  have b' : b = r * sin θ := by
    dsimp [r]; linear_combination -b * sin_sq_add_cos_sq θ + cos θ * tangent
  have hr : r ≠ 0 := by
    intro e
    apply hf.2.2
    exact ⟨by simpa [e] using a', by simpa [e] using b'⟩
  refine ⟨r, hr, a', b', ?_⟩
  change f.level = c + r * cos δ
  dsimp [r,c,a,b]
  linear_combination -v0 - sin δ * tangent

private lemma parallel_face_edges {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {j k : ℤ} {f g : Face}
    (hf : SideOnFace P j f) (hg : SideOnFace P k g) (hax : f.axis = g.axis) :
    ∃ m : ℤ, 2*(j-k) = m*(n : ℤ) := by
  obtain ⟨r,hr,ra,rb,-⟩ := side_face_row hn hf
  obtain ⟨s,hs,sa,sb,-⟩ := side_face_row hn hg
  rw [← hax] at sa sb
  have zero : sin (edgeAngle n j - edgeAngle n k) = 0 := by
    apply (mul_eq_zero.mp (show r*s*sin (edgeAngle n j-edgeAngle n k) = 0 by
      rw [sin_sub]; linear_combination (s * cos (edgeAngle n k)) * (sb-rb) -
        (s * sin (edgeAngle n k)) * (sa-ra))).resolve_left
      (mul_ne_zero hr hs)
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp zero
  refine ⟨m, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have he : (m : ℝ) * π = 2 * π * ((j : ℝ)-k) / n := by
    rw [hm]; unfold edgeAngle RegPoly.angle; ring
  have he' : 2*((j : ℝ)-k) = (m : ℝ)*n := by
    have H := (eq_div_iff hnR).mp he
    apply mul_left_cancel₀ pi_ne_zero
    linear_combination -H
  exact_mod_cast he'

private lemma same_face_edges {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {j k : ℤ} {f : Face}
    (hf : SideOnFace P j f) (hg : SideOnFace P k f) : ∃ m : ℤ, j-k = m*(n : ℤ) := by
  obtain ⟨r,hr,ra,rb,rl⟩ := side_face_row hn hf
  obtain ⟨s,hs,sa,sb,sl⟩ := side_face_row hn hg
  have e : r = s := mul_right_cancel₀ (cos_pi_div_pos hn).ne' (by linarith)
  rw [← e] at sa sb
  have a : cos (edgeAngle n j) = cos (edgeAngle n k) := mul_left_cancel₀ hr (ra.symm.trans sa)
  have b : sin (edgeAngle n j) = sin (edgeAngle n k) := mul_left_cancel₀ hr (rb.symm.trans sb)
  have one : cos (edgeAngle n j-edgeAngle n k) = 1 := by
    rw [cos_sub,a,b]; nlinarith [sin_sq_add_cos_sq (edgeAngle n k)]
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp one
  refine ⟨m, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have he : (m : ℝ) * (2*π) = 2 * π * ((j : ℝ)-k) / n := by
    rw [hm]; unfold edgeAngle RegPoly.angle; ring
  have he' : (j : ℝ)-k = (m : ℝ)*n := by
    have H := (eq_div_iff hnR).mp he
    apply mul_left_cancel₀ pi_ne_zero
    linear_combination -H/2
  exact_mod_cast he'

private lemma section_face_injective {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n}
    (f : Fin n → Face) (hf : ∀ j : Fin n, SideOnFace P j.val (f j)) : Function.Injective f := by
  intro j k e
  have hg := hf k
  rw [← e] at hg
  obtain ⟨m,hm⟩ := same_face_edges hn (hf j) hg
  apply Fin.ext
  have jn : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have kn : (k.val : ℤ) < n := by exact_mod_cast k.isLt
  have npos : (0 : ℤ) < n := by omega
  rcases lt_trichotomy m 0 with h | rfl | h
  · have hm' : m*(n : ℤ) ≤ -(n : ℤ) := by nlinarith
    omega
  · omega
  · have hm' : (n : ℤ) ≤ m*(n : ℤ) := by nlinarith
    omega

/-- A regular whole cube section has three, four or six sides. -/
theorem regular_section_side_count {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n}
    {u : Pt} {h : ℝ} (hP : planeSection u h = P.filled) : n = 3 ∨ n = 4 ∨ n = 6 := by
  classical
  choose f hf using fun j : Fin n => section_side_on_face hn hP j.val
  have card := Fintype.card_le_of_injective f (section_face_injective hn f hf)
  rw [Fintype.card_fin, show Fintype.card Face = 6 by decide] at card
  have ne5 : n ≠ 5 := by
    intro e; subst n
    have inj : Function.Injective (fun j : Fin 5 => (f j).axis) := by
      intro j k he
      obtain ⟨m,hm⟩ := parallel_face_edges hn (hf j) (hf k) he
      apply Fin.ext
      have hj := j.isLt; have hk := k.isLt
      norm_num at hm
      omega
    have impossible := Fintype.card_le_of_injective _ inj
    simpa using impossible
  omega

private lemma section_inscribed_of_axes {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled)
    (haxes : ∀ i : Fin 3, ∃ j : ℤ, ∃ f : Face, f.axis = i ∧ SideOnFace P j f) : Inscribed P := by
  constructor
  · intro j
    obtain ⟨f,hf⟩ := section_side_on_face hn hP j
    exact ⟨f,hf.1⟩
  · rintro ⟨f,hf⟩
    obtain ⟨j,g,he,hg⟩ := haxes f.axis
    have hv : ¬ (P.a f.axis = 0 ∧ P.b f.axis = 0) := he ▸ hg.2.2
    obtain ⟨m,hm⟩ := same_face_edges hn (show SideOnFace P 1 f from ⟨hf 1,hf 2,hv⟩)
      (show SideOnFace P 0 f from ⟨hf 0,hf 1,hv⟩)
    have nh : (3 : ℤ) ≤ n := by exact_mod_cast hn
    rcases lt_trichotomy m 0 with hm' | hm' | hm' <;> nlinarith

private lemma section_triangle_side {P : RegPoly 3} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled) : 0 < P.side ∧ P.side ≤ √2 := by
  classical
  choose f hf using fun j : Fin 3 => section_side_on_face (by decide) hP j.val
  have inj : Function.Injective (fun j : Fin 3 => (f j).axis) := by
    intro j k he
    obtain ⟨m,hm⟩ := parallel_face_edges (by decide) (hf j) (hf k) he
    apply Fin.ext
    have hj := j.isLt; have hk := k.isLt
    norm_num at hm
    omega
  have surj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩ |>.2
  have hp := section_inscribed_of_axes (by decide) hP (fun i => by
    obtain ⟨j,hj⟩ := surj i
    exact ⟨j.val,f j,hj,hf j⟩)
  refine ⟨?_, triangleBound _ ⟨P,hp,rfl⟩⟩
  simp only [RegPoly.side, Nat.cast_ofNat, sin_pi_div_three]
  exact mul_pos (mul_pos (by norm_num) P.R_pos) (by positivity)

private lemma section_hexagon_side {P : RegPoly 6} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled) : P.side = √2/2 := by
  classical
  choose f hf using fun j : Fin 6 => section_side_on_face (by decide) hP j.val
  have surj := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨section_face_injective (by decide) f hf, by decide⟩ |>.2
  have hp := section_inscribed_of_axes (by decide) hP (fun i => by
    obtain ⟨j,hj⟩ := surj ⟨i,false⟩
    exact ⟨j.val,f j,congrArg Face.axis hj,hf j⟩)
  have two (i : Fin 3) (top : Bool) : (faceSet P i (Face.mk i top).level).card = 2 := by
    obtain ⟨j,hj⟩ := surj ⟨i,top⟩
    have he := hf j
    rw [hj] at he
    have lower := two_le_face_card_of_adjacent (by decide) P i _ _ he.1.2 he.2.1.2
    have upper := card_face_le_two (by decide) hp i (face_level_cases ⟨i,top⟩)
    omega
  have row (i : Fin 3) : P.a i ^ 2 + P.b i ^ 2 = 1/3 := by
    have a0 : (faceSet P i 0).card = 2 := two i false
    have a1 : (faceSet P i 1).card = 2 := two i true
    have a := amp_of_two_two (by decide) hp i (by omega) (by omega)
    norm_num [cos_pi_div_six] at a
    have e := congrArg (· ^ 2) a
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, sqrt3_sq] at e
    norm_num at e
    nlinarith
  have rsq : P.R^2 = 1/2 := by linarith [P.sum_sq_coeffs,row 0,row 1,row 2]
  have hs : P.side = P.R := by simp [RegPoly.side, sin_pi_div_six]; ring
  rw [hs]
  apply (pow_left_inj₀ P.R_pos.le (by positivity) two_ne_zero).mp
  rw [rsq, div_pow, sqrt2_sq]; norm_num

private lemma square_edge_angles (j : ℤ) :
    edgeAngle 4 (j+1) = edgeAngle 4 j + π/2 ∧
    edgeAngle 4 (j+2) = edgeAngle 4 j + π ∧
    edgeAngle 4 (j+3) = edgeAngle 4 j + π/2 + π := by
  unfold edgeAngle RegPoly.angle
  push_cast
  constructor; · ring
  constructor <;> ring

set_option maxHeartbeats 1000000 in
private lemma square_side_of_faces {P : RegPoly 4} (j : ℤ) (f0 f1 f2 f3 : Face)
    (h0 : SideOnFace P j f0) (h1 : SideOnFace P (j+1) f1)
    (h2 : SideOnFace P (j+2) f2) (h3 : SideOnFace P (j+3) f3)
    (h02 : f0.axis = f2.axis) : P.side = 1 := by
  let θ := edgeAngle 4 j
  let Q := RegPoly.ofFrame 4 P.c P.a P.b P.R P.R_pos P.a_sq P.b_sq P.ab θ
  let U := Q.a
  let V := Q.b
  have adef (i : Fin 3) : U i = cos θ * P.a i + sin θ * P.b i := rfl
  have bdef (i : Fin 3) : V i = -(sin θ) * P.a i + cos θ * P.b i := rfl
  have uu : dot U U = P.R^2 := Q.a_sq
  have vv : dot V V = P.R^2 := Q.b_sq
  have uv : dot U V = 0 := Q.ab
  obtain ⟨e1,e2,e3⟩ := square_edge_angles j
  obtain ⟨r0,hr0,a0,b0,l0⟩ := side_face_row (by decide) h0
  obtain ⟨r1,hr1,a1,b1,l1⟩ := side_face_row (by decide) h1
  obtain ⟨r2,hr2,a2,b2,l2⟩ := side_face_row (by decide) h2
  obtain ⟨r3,hr3,a3,b3,l3⟩ := side_face_row (by decide) h3
  simp only [e1, cos_add_pi_div_two, sin_add_pi_div_two] at a1 b1
  simp only [e2, cos_add_pi, sin_add_pi] at a2 b2
  simp only [e3, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two] at a3 b3
  have uv0 : U f0.axis = r0 ∧ V f0.axis = 0 := by
    rw [adef,bdef,a0,b0]
    constructor
    · linear_combination r0 * sin_sq_add_cos_sq θ
    · ring
  have uv1 : U f1.axis = 0 ∧ V f1.axis = r1 := by
    rw [adef,bdef,a1,b1]
    constructor
    · ring
    · linear_combination r1 * sin_sq_add_cos_sq θ
  have uv2 : U f2.axis = -r2 := by
    rw [adef,a2,b2]
    linear_combination -r2 * sin_sq_add_cos_sq θ
  have uv3 : U f3.axis = 0 ∧ V f3.axis = -r3 := by
    rw [adef,bdef,a3,b3]
    constructor
    · ring
    · linear_combination -r3 * sin_sq_add_cos_sq θ
  have ne01 : f0.axis ≠ f1.axis := by
    intro e
    exact hr0 (uv0.1.symm.trans (e ▸ uv1.1))
  have ne03 : f0.axis ≠ f3.axis := by
    intro e
    exact hr0 (uv0.1.symm.trans (e ▸ uv3.1))
  have lev_ne02 : f0.level ≠ f2.level := by
    intro e
    have ef := face_eq_of_axis_level h02 e
    rw [← ef] at h2
    obtain ⟨m,hm⟩ := same_face_edges (by decide) h0 h2
    norm_num at hm
    omega
  have level_sq {a b : Face} (hne : a.level ≠ b.level) : (a.level-b.level)^2 = 1 := by
    rcases face_level_cases a with ha | ha <;> rcases face_level_cases b with hb | hb <;>
      first | exact (hne (ha.trans hb.symm)).elim | rw [ha,hb]; norm_num
  have C : cos (π/4)^2 = 1/2 := by rw [cos_pi_div_four, div_pow, sqrt2_sq]; norm_num
  have sq0 : 2 * (U f0.axis)^2 = 1 := by
    have a := level_sq lev_ne02
    have e : f0.level - f2.level = 2 * U f0.axis * cos (π/4) := by
      have v2 := uv2
      rw [← h02] at v2 l2
      simp only [Nat.cast_ofNat] at l0 l2
      rw [l0,l2]
      linarith [congrArg (fun x : ℝ => x*cos (π/4)) uv0.1,
        congrArg (fun x : ℝ => x*cos (π/4)) v2]
    rw [e, mul_pow, mul_pow, C] at a
    nlinarith
  have radius : P.R^2 = 1/2 := by
    by_cases e : f1.axis = f3.axis
    · have lev_ne13 : f1.level ≠ f3.level := by
        intro h
        have hf := face_eq_of_axis_level e h
        rw [← hf] at h3
        obtain ⟨m,hm⟩ := same_face_edges (by decide) h1 h3
        norm_num at hm
        omega
      have a := level_sq lev_ne13
      have diff : f1.level - f3.level = 2 * V f1.axis * cos (π/4) := by
        have v3 := uv3.2
        rw [← e] at v3 l3
        simp only [Nat.cast_ofNat] at l1 l3
        rw [l1,l3]
        linarith [congrArg (fun x : ℝ => x*cos (π/4)) uv1.2,
          congrArg (fun x : ℝ => x*cos (π/4)) v3]
      rw [diff,mul_pow,mul_pow,C] at a
      have key (x y : Fin 3) (hne : x ≠ y) (hx : V x = 0) (hy : U y = 0)
          (x2 : 2*(U x)^2 = 1) (y2 : 2*(V y)^2 = 1) : P.R^2 = 1/2 := by
        rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
          first | contradiction | (
            unfold dot at uu vv uv
            simp [hx,hy] at uu vv uv
            rcases uv with hz | hz
            · simp [hz] at uu; linarith only [uu,x2]
            · simp [hz] at vv; linarith only [vv,y2])
      exact key _ _ ne01 uv0.2 uv1.1 sq0 (by nlinarith)
    · have key (x y z : Fin 3) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
          (hy : U y = 0) (hz : U z = 0) (x2 : 2*(U x)^2 = 1) : P.R^2 = 1/2 := by
        rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
          rcases fin3_cases z with rfl | rfl | rfl <;> first | contradiction | (
            unfold dot at uu
            simp [hy,hz] at uu
            linarith only [uu,x2])
      exact key _ _ _ ne01 ne03 e uv1.1 uv3.1 sq0
  have hside : P.side = P.R * √2 := by simp [RegPoly.side, sin_pi_div_four]; ring
  rw [hside]
  apply (pow_left_inj₀ (mul_nonneg P.R_pos.le (Real.sqrt_nonneg 2)) (by norm_num) two_ne_zero).mp
  rw [mul_pow, radius, sqrt2_sq]; norm_num

private lemma section_square_side {P : RegPoly 4} {u : Pt} {h : ℝ}
    (hP : planeSection u h = P.filled) : P.side = 1 := by
  classical
  choose f hf using fun j : Fin 4 => section_side_on_face (by decide) hP j.val
  have repeat_axis : ∃ j k : Fin 4, j ≠ k ∧ (f j).axis = (f k).axis := by
    by_contra H
    push Not at H
    have inj : Function.Injective (fun j : Fin 4 => (f j).axis) := by
      intro j k e
      by_contra ne
      exact H j k ne e
    have hc := Fintype.card_le_of_injective _ inj
    simpa using hc
  obtain ⟨j,k,hjk,ha⟩ := repeat_axis
  have jn := j.isLt; have kn := k.isLt
  obtain ⟨m,hm⟩ := parallel_face_edges (by decide) (hf j) (hf k) ha
  have hne : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  have shift : (j.val : ℤ)+2 = k.val ∨ (j.val : ℤ)+2 = k.val+4 := by norm_num at hm; omega
  have hk : SideOnFace P ((j.val : ℤ)+2) (f k) := by
    rcases shift with e | e
    · rw [e]; exact hf k
    · rw [e]
      have k0 := P.vertex_add_n (by decide) (k.val : ℤ)
      have k1 := P.vertex_add_n (by decide) ((k.val : ℤ)+1)
      norm_num at k0 k1
      unfold SideOnFace
      rw [k0, show (k.val : ℤ)+4+1 = k.val+1+4 by ring, k1]
      exact hf k
  obtain ⟨f1,h1⟩ := section_side_on_face (by decide) hP ((j.val : ℤ)+1)
  obtain ⟨f3,h3⟩ := section_side_on_face (by decide) hP ((j.val : ℤ)+3)
  exact square_side_of_faces (j.val : ℤ) (f j) f1 (f k) f3 (hf j) h1 hk h3 ha

/-- The unit square in the plane `z = 1/2`. -/
def unitSquareSection : RegPoly 4 where
  c := ![1/2,1/2,1/2]
  a := ![1/2,1/2,0]
  b := ![-1/2,1/2,0]
  R := √2/2
  R_pos := by positivity
  a_sq := by simp [dot,div_pow,sqrt2_sq]; norm_num
  b_sq := by simp [dot,div_pow,sqrt2_sq]; norm_num
  ab := by norm_num [dot]

lemma unitSquareSection_vertices :
    unitSquareSection.vertex 0 = ![1,1,1/2] ∧ unitSquareSection.vertex 1 = ![0,1,1/2] ∧
    unitSquareSection.vertex 2 = ![0,0,1/2] ∧ unitSquareSection.vertex 3 = ![1,0,1/2] := by
  have e0 : RegPoly.angle 4 0 = 0 := angle_zero _
  have e1 : RegPoly.angle 4 1 = π/2 := by norm_num [RegPoly.angle]; ring
  have e2 : RegPoly.angle 4 2 = π := by norm_num [RegPoly.angle]; ring
  have e3 : RegPoly.angle 4 3 = π+π/2 := by norm_num [RegPoly.angle]; ring
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num
    [RegPoly.vertex_apply,unitSquareSection,e0,e1,e2,e3,cos_add_pi_div_two,sin_add_pi_div_two]

theorem square_whole_section : planeSection ![0,0,1] (1/2) = unitSquareSection.filled := by
  obtain ⟨v0,v1,v2,v3⟩ := unitSquareSection_vertices
  refine section_eq_hull_of_extremes (by decide) _ _ _ ?_ ?_
  · intro j
    rw [unitSquareSection.vertex_emod (by decide) j]
    change unitSquareSection.vertex (j%4) ∈ _
    have cases : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rcases cases with e | e | e | e <;> rw [e] <;> simp only [v0,v1,v2,v3,planeSection,Set.mem_setOf_eq]
    all_goals constructor
    all_goals first | (intro i; fin_cases i <;> norm_num) | norm_num [dot]
  · intro p hp
    obtain ⟨i,j,hij,hi,hj⟩ := planeSection_extreme_two_walls hp
    obtain ⟨_,hs⟩ := hp.1
    have pz : p 2 = 1/2 := by simpa [dot] using hs
    have notz : ¬ Lv (p 2) := by rw [pz]; norm_num [Lv]
    have pxy : Lv (p 0) ∧ Lv (p 1) := by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> tauto
    rcases pxy with ⟨hx,hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨2, by rw [v2]; funext i; fin_cases i <;> simp [hx,hy,pz]⟩
    · exact ⟨1, by rw [v1]; funext i; fin_cases i <;> simp [hx,hy,pz]⟩
    · exact ⟨3, by rw [v3]; funext i; fin_cases i <;> simp [hx,hy,pz]⟩
    · exact ⟨0, by rw [v0]; funext i; fin_cases i <;> simp [hx,hy,pz]⟩

/-- The possible sizes of whole regular sections of the unit cube. -/
def SectionLengths (n : ℕ) : Set ℝ :=
  {s | ∃ (P : RegPoly n) (u : Pt) (h : ℝ), u ≠ 0 ∧ planeSection u h = P.filled ∧ P.side = s}

/-- Section 3's classification, including all possible side lengths and attainment. -/
theorem regular_section_classification {n : ℕ} (hn : 3 ≤ n) (s : ℝ) :
    s ∈ SectionLengths n ↔
      (n = 3 ∧ 0 < s ∧ s ≤ √2) ∨ (n = 4 ∧ s = 1) ∨ (n = 6 ∧ s = √2/2) := by
  have v1 : (1 : Pt) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
  constructor
  · rintro ⟨P,u,h,-,he,rfl⟩
    rcases regular_section_side_count hn he with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,section_triangle_side he⟩
    · exact Or.inr (Or.inl ⟨rfl,section_square_side he⟩)
    · exact Or.inr (Or.inr ⟨rfl,section_hexagon_side he⟩)
  · rintro (⟨rfl,hs,hs2⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have rt : 0 < √(2 : ℝ) := by positivity
      let k := s/√2
      have hk : 0 < k := div_pos hs rt
      have hk1 : k ≤ 1 := (div_le_one rt).mpr hs2
      exact ⟨triangleSection k hk,1,k,v1,triangle_whole_section _ _ hk1,by
        rw [triangleSection_side]; exact div_mul_cancel₀ _ rt.ne'⟩
    · have vz : (![0,0,1] : Pt) ≠ 0 := by intro h; have := congrFun h 2; norm_num at this
      exact ⟨unitSquareSection,![0,0,1],1/2,vz,square_whole_section,section_square_side square_whole_section⟩
    · exact ⟨_,1,3/2,v1,hexagon_whole_section,section_hexagon_side hexagon_whole_section⟩

/-- A doubled regular section has every vertex on the cube surface. -/
theorem doubled_section_surface {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {Q : RegPoly (2*n)}
    {u : Pt} {h : ℝ} (hP : planeSection u h = P.filled) (hQ : IsDoubling P Q) :
    ∀ j, OnSurface (Q.vertex j) := by
  intro j
  let k := j/2
  obtain ⟨f,hf⟩ := section_side_on_face hn hP k
  have seg : Q.vertex j ∈ openSegment ℝ (P.vertex k) (P.vertex (k+1)) := by
    have hj : j = 2*k ∨ j = 2*k+1 := by dsimp [k]; omega
    rcases hj with e | e
    · rw [e]; exact (hQ.2.2 k).1
    · rw [e]; exact (hQ.2.2 k).2
  exact ⟨f,(onFace_of_openSegment hf.1.1 hf.2.1.1 seg).mpr ⟨hf.1,hf.2.1⟩⟩

/-- The side lengths produced by applying geometric doubling to a whole regular section. -/
def DoubledSectionLengths (n : ℕ) : Set ℝ :=
  {s | ∃ (P : RegPoly n) (Q : RegPoly (2*n)) (u : Pt) (h : ℝ), u ≠ 0 ∧
    planeSection u h = P.filled ∧ IsDoubling P Q ∧ Q.side = s}

private lemma doubled_triangle_ratio : tan (π/6) / tan (π/3) = 1/3 := by
  rw [tan_pi_div_six,tan_pi_div_three,div_div,← sq, sqrt3_sq]

private lemma doubled_hexagon_ratio : (√2/2) * tan (π/12) / tan (π/6) = sDodec := by
  have hc4 : cos (π/4) ≠ 0 := (cos_pi_div_pos (n := 4) (by decide)).ne'
  have hc6 : cos (π/6) ≠ 0 := (cos_pi_div_pos (n := 6) (by decide)).ne'
  have hreg : (∀ k : ℤ, π/4 ≠ (2*(k : ℝ)+1)*π/2) ∧
      (∀ k : ℤ, π/6 ≠ (2*(k : ℝ)+1)*π/2) := by
    constructor <;> intro k e
    · apply hc4; rw [e]; exact (Real.cos_eq_zero_iff).mpr ⟨k,rfl⟩
    · apply hc6; rw [e]; exact (Real.cos_eq_zero_iff).mpr ⟨k,rfl⟩
  rw [show π/12 = π/4-π/6 by ring, tan_sub (Or.inl hreg), tan_pi_div_four,tan_pi_div_six]
  have hn : (√3 : ℝ) ≠ 0 := by positivity
  have hp : 0 < (1 : ℝ) + 1/√3 := by positivity
  have h3 := sqrt3_sq
  unfold sDodec
  rw [show √6 = √2 * √3 by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  field_simp
  linear_combination -h3

/-- Section 4's exact image of the doubling construction. -/
theorem doubling_section_classification {n : ℕ} (hn : 3 ≤ n) (s : ℝ) :
    s ∈ DoubledSectionLengths n ↔
      (n = 3 ∧ 0 < s ∧ s ≤ √2/3) ∨ (n = 4 ∧ s = sOct4) ∨ (n = 6 ∧ s = sDodec) := by
  have side {n : ℕ} (hn : 3 ≤ n) {P : RegPoly n} {Q : RegPoly (2*n)} (hQ : IsDoubling P Q) :
      Q.side = P.side * tan (π/(2*n)) / tan (π/n) := by
    simpa only [RegPoly.side, Nat.cast_mul, Nat.cast_ofNat] using (doubling_side hn hQ.2.1).2
  have tri (x : ℝ) : x * tan (π/(2*(3:ℕ))) / tan (π/(3:ℕ)) = x/3 := by
    norm_num only [Nat.cast_ofNat, show (2 : ℝ)*3 = 6 by norm_num]
    rw [mul_div_assoc,doubled_triangle_ratio]; ring
  have sqr (x : ℝ) : x * tan (π/(2*(4:ℕ))) / tan (π/(4:ℕ)) = x*sOct4 := by
    norm_num only [Nat.cast_ofNat, show (2 : ℝ)*4 = 8 by norm_num]
    rw [tan_pi_div_eight,tan_pi_div_four,div_one,sOct4]
  constructor
  · rintro ⟨P,Q,u,h,hu,hP,hQ,rfl⟩
    have hcase := (regular_section_classification hn _).mp ⟨P,u,h,hu,hP,rfl⟩
    rcases hcase with ⟨rfl,hlo,hhi⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · rw [side hn hQ,tri]; exact Or.inl ⟨rfl,by linarith,by linarith⟩
    · rw [side hn hQ,sqr,he,one_mul]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · rw [side hn hQ,he]; exact Or.inr (Or.inr ⟨rfl,by convert doubled_hexagon_ratio using 2 <;> norm_num⟩)
  · rintro (⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · obtain ⟨P,u,h,hu,hP,hs⟩ := (regular_section_classification hn (3*s)).mpr
        (Or.inl ⟨rfl,by linarith,by linarith⟩)
      obtain ⟨Q,hQ,hside⟩ := exists_doubling hn P
      exact ⟨P,Q,u,h,hu,hP,hQ,by rw [hside,tri,hs]; ring⟩
    · obtain ⟨P,u,h,hu,hP,hs⟩ := (regular_section_classification hn 1).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      obtain ⟨Q,hQ,hside⟩ := exists_doubling hn P
      exact ⟨P,Q,u,h,hu,hP,hQ,by rw [hside,sqr,hs,one_mul]⟩
    · obtain ⟨P,u,h,hu,hP,hs⟩ := (regular_section_classification hn (√2/2)).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
      obtain ⟨Q,hQ,hside⟩ := exists_doubling hn P
      exact ⟨P,Q,u,h,hu,hP,hQ,by rw [hside,hs]; convert doubled_hexagon_ratio using 2 <;> norm_num⟩

/-! ### The tilted pentagon, heptagon exclusion and nonagon section -/

/-- The cutting plane of the tilted pentagon, with normal `(1,1,k)` and
height `h`. The third coordinate of a point is independent of the parameter `r`. -/
def tpHeight (r : ℝ) : ℝ := 2*phi*(1-r)

def tpSlope (r : ℝ) : ℝ := (tpHeight r-r)/tpZ r

theorem tilted_pentagon_plane {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax)
    (hr : 0 < r) (hz : tpZ r ^ 2 = tpG r) :
    (tpPoly r hr hz).filled ⊆ planeSection ![1,1,tpSlope r] (tpHeight r) := by
  have hp := tpPoly_inscribed h0 h1 hr hz
  have z0 := (tp_range h0 h1).2.2.1
  have hmul : tpSlope r * tpZ r = tpHeight r-r := div_mul_cancel₀ _ z0.ne'
  have ph : (3-√5)/2 = 2-phi := by unfold phi; ring
  have contact (j : ℕ) (hj : j < 5) : dot ![1,1,tpSlope r] (tpP r (tpZ r) j) = tpHeight r := by
    interval_cases j <;> simp [dot,tpP,ph]
    · linarith
    · unfold tpHeight at hmul ⊢
      linear_combination (2-phi)*hmul + (2*(r-1))*phi_sq
    · unfold tpHeight; ring
    · unfold tpHeight at hmul ⊢
      linear_combination (2-phi)*hmul + (2*(r-1))*phi_sq
    · linarith
  apply convexHull_min _ (convex_planeSection _ _)
  rintro _ ⟨j,rfl⟩
  refine ⟨inCube_of_onSurface (hp.1 j),?_⟩
  rw [(tpPoly r hr hz).vertex_emod (by decide) j]
  let m := (j % 5).toNat
  have eq : (m : ℤ) = j % (5:ℕ) := by dsimp [m]; norm_num; omega
  have hm : m < 5 := by dsimp [m]; omega
  rw [← eq, show (tpPoly r hr hz).vertex m = tpP r (tpZ r) m from
    funext (tpPoly_vertex hr hz m hm)]
  exact contact m hm

/-- The corner-contact equation means that the whole section passes through
the ceiling corner `(0,0,1)`. -/
theorem tilted_pentagon_corner_iff {r : ℝ} (h0 : tpR0 < r) (h1 : r ≤ tpRmax) :
    (![0,0,1] : Pt) ∈ planeSection ![1,1,tpSlope r] (tpHeight r) ↔ tpZ r = ccRHS r := by
  have z0 := (tp_range h0 h1).2.2.1
  have hpos : 0 < tpHeight r := by unfold tpHeight; nlinarith [phi_pos,tpRmax_bounds.2]
  have hc : InCube (![0,0,1] : Pt) := by intro i; fin_cases i <;> norm_num
  simp only [planeSection,Set.mem_setOf_eq,hc,true_and,dot,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,mul_zero,mul_one,zero_add]
  unfold tpSlope
  rw [div_eq_iff z0.ne']
  change tpHeight r-r = tpHeight r * tpZ r ↔ tpZ r = 1-r/tpHeight r
  rw [sub_div' hpos.ne']
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- The tilted family passes through the specified ceiling corner at exactly
one positive height, at the parameter bounded in the appendix. -/
theorem tilted_pentagon_corner_unique :
    ∃ r : ℝ, tpR0 < r ∧ r ≤ tpRmax ∧ 0.4925 < r ∧ r < 0.4935 ∧
      (![0,0,1] : Pt) ∈ planeSection ![1,1,tpSlope r] (tpHeight r) ∧
      ∀ r', tpR0 < r' → r' ≤ tpRmax →
        (![0,0,1] : Pt) ∈ planeSection ![1,1,tpSlope r'] (tpHeight r') → r' = r := by
  obtain ⟨r,⟨r0,r1,he⟩,lo,hi,uniq⟩ := cornerContact
  have r0' : tpR0 < r := by linarith [tpR0_bounds.2]
  exact ⟨r,r0',r1,lo,hi,(tilted_pentagon_corner_iff r0' r1).mpr he,
    fun t t0 t1 ht => uniq t t0.le t1 ((tilted_pentagon_corner_iff t0 t1).mp ht)⟩

private lemma nonconstant_frame {n : ℕ} (hn : 3 ≤ n) (P : RegPoly n) (i : Fin 3)
    (h : ∀ j : ℤ, P.vertex j i = P.vertex 0 i) : P.a i = 0 ∧ P.b i = 0 := by
  let α := 2*π/(n : ℝ)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < α ∧ α < π := by
    constructor
    · dsimp [α]; positivity
    · dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hc : cos α < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by norm_num) hα.2.le hα.1
  have u := h 1; have v := h (-1)
  simp only [RegPoly.vertex_apply,angle_zero,cos_zero,sin_zero,one_mul,zero_mul,add_zero] at u v
  rw [show RegPoly.angle n 1 = α by simp [RegPoly.angle,α]] at u
  rw [show RegPoly.angle n (-1) = -α by simp [RegPoly.angle,α,neg_div],cos_neg,sin_neg] at v
  have hb : P.b i = 0 := (mul_eq_zero.mp (show sin α * P.b i = 0 by linarith)).resolve_left hs.ne'
  have ha : P.a i = 0 :=
    (mul_eq_zero.mp (show (cos α-1)*P.a i = 0 by rw [hb] at u; linarith)).resolve_left (by linarith)
  exact ⟨ha,hb⟩

private lemma heptagon_side_lt {P : RegPoly 7} (hP : Inscribed P) : P.side < 0.555 := by
  have h : P.side ∈ SideLengths 7 := ⟨P,hP,rfl⟩
  rw [show SideLengths 7 = {sHept4,sHept5,sHept6} from heptagons] at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with e | e | e <;> rw [e]
  · have c : 0.9009 < cos (π/7) := c7_bounds.1
    unfold sHept4
    apply (Real.sqrt_lt' (by norm_num)).mpr
    have h' : 2 / cos (π/7) < 2.3 := by rw [div_lt_iff₀ (by linarith : 0 < cos (π/7))]; linarith
    linarith
  · have c : 0.9009 < cos (π/7) := c7_bounds.1
    have s : sin (π/7) < 0.4341 := s7_bounds.2
    have q : cos (3*π/7) < 0.2236 := trig7_bounds.2.2.2.2.2.2.2
    have b : √(1+cos (3*π/7)) < 1.11 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    unfold sHept5
    rw [div_lt_iff₀ (by linarith : 0 < 1+cos (π/7))]
    nlinarith [mul_nonneg (sub_nonneg.mpr s.le) (Real.sqrt_nonneg (1+cos (3*π/7))),
      mul_pos (sub_pos.mpr b) (show (0:ℝ) < 0.4341 by norm_num)]
  · have s : sin (π/7) < 0.4341 := s7_bounds.2
    have r := heptRoot_bounds.2
    have rt := sqrt2_bounds.2
    have p : 0 ≤ heptRoot * sin (π/7) := mul_nonneg (by linarith [heptRoot_bounds.1]) s7_pos.le
    have q : heptRoot * sin (π/7) ≤ 0.4495 * 0.4341 :=
      mul_le_mul r.le s.le s7_pos.le (by norm_num)
    unfold sHept6
    nlinarith [mul_le_mul rt.le q p (show (0:ℝ) ≤ 1.415 by norm_num)]

/-- A planar heptagon cannot have every vertex on the boundary of the
intersection of three equal-width strips whose normals are spaced by 120°.
Such strips describe a three-fold symmetric equiangular hexagon. -/
theorem hept_not_threefold (R w θ : ℝ) (hR : 0 < R) (hw : 0 < w) (l : Fin 3 → ℝ) :
    let coord := fun (j : ℤ) (i : Fin 3) => R*cos (RegPoly.angle 7 j-(θ+2*π*i.val/3))
    ¬ ((∀ j i, l i ≤ coord j i ∧ coord j i ≤ l i+w) ∧
      (∀ j, ∃ i, coord j i = l i ∨ coord j i = l i+w)) := by
  intro coord H
  obtain ⟨boxes,contact⟩ := H
  let M := R/w
  have hM : 0 < M := div_pos hR hw
  let z := 7*(θ-π)/(2*π)
  let Q := triPoly 7 M 0 z hM
  let P : RegPoly 7 := {Q with c := fun i => -l i / w}
  have coeff (i : Fin 3) : P.a i ^ 2 + P.b i ^ 2 = M^2 := by
    simp only [P,Q,triPoly]
    linear_combination M^2 * sin_sq_add_cos_sq (triAngle 7 z i)
  have v (j : ℤ) (i : Fin 3) : P.vertex j i = (coord j i-l i)/w := by
    have e : triAngle 7 z i = θ+2*π*i.val/3-π := by
      unfold triAngle z; norm_num; field_simp; ring
    rw [RegPoly.vertex_apply]
    simp only [P,Q,triPoly,e]
    have eq : RegPoly.angle 7 j-(θ+2*π*i.val/3-π) = (RegPoly.angle 7 j-(θ+2*π*i.val/3))+π := by ring
    have f := cos_sub (RegPoly.angle 7 j) (θ+2*π*i.val/3-π)
    rw [eq,cos_add_pi] at f
    dsimp [coord,M]
    linear_combination (R/w)*f
  have hp : Inscribed P := by
    constructor
    · intro j
      have hc : InCube (P.vertex j) := by
        intro i
        rw [v,le_div_iff₀ hw, div_le_iff₀ hw]
        constructor <;> linarith [(boxes j i).1,(boxes j i).2]
      obtain ⟨i,hc'⟩ := contact j
      rcases hc' with h | h
      · exact ⟨⟨i,false⟩,hc,by rw [v,h]; simp [Face.level]⟩
      · exact ⟨⟨i,true⟩,hc,by rw [v,h]; simp [Face.level,hw.ne']⟩
    · rintro ⟨f,hf⟩
      have he := nonconstant_frame (by decide) P f.axis (fun j => (hf j).2.trans (hf 0).2.symm)
      have h := coeff f.axis
      rw [he.1,he.2] at h
      nlinarith [sq_pos_of_pos hM]
  have full : ∃ i : Fin 3, (faceSet P i 0).card + (faceSet P i 1).card = 3 := by
    have h := card_le_sum_faces hp
    simp only [Fin.sum_univ_three] at h
    have b := odd_pair_card_le_three hp (show Odd 7 from ⟨3,by decide⟩)
    have b0 := b 0; have b1 := b 1; have b2 := b 2
    have h' : (faceSet P 0 0).card + (faceSet P 0 1).card = 3 ∨
        (faceSet P 1 0).card + (faceSet P 1 1).card = 3 ∨
        (faceSet P 2 0).card + (faceSet P 2 1).card = 3 := by omega
    rcases h' with h0 | h1 | h2
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
  obtain ⟨i,hi⟩ := full
  have amp := amp_of_odd_three hp (show Odd 7 from ⟨3,by decide⟩) i hi
  rw [coeff,Real.sqrt_sq hM.le] at amp
  change M*(1+c7) = 1 at amp
  have Mlow : 0.525 < M := by
    by_contra h
    push Not at h
    have a := mul_le_mul h (show 1+c7 ≤ 1.9011 by linarith [c7_bounds.2])
      (by linarith [c7_bounds.1] : 0 ≤ 1+c7) (by norm_num : (0:ℝ) ≤ 0.525)
    linarith
  have rsq : P.R^2 = 3/2 * M^2 := triPoly_R_sq (n := 7) (c₀ := 0) (z₀ := z) hM
  have rlow : 0.64 < P.R := by
    by_contra h
    push Not at h
    have m := mul_pos (sub_pos.mpr Mlow) (show 0 < M+0.525 by linarith)
    have r := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.64+P.R by linarith [P.R_pos])
    nlinarith
  have side := heptagon_side_lt hp
  change 2*P.R*s7 < 0.555 at side
  have lo := mul_lt_mul rlow s7_bounds.1.le (by norm_num : (0:ℝ) < 0.4336) P.R_pos.le
  linarith

/-- Circumradius fixed by the floor and ceiling contacts in the octagon tilt. -/
def octTiltRadius (k : ℝ) : ℝ := √(1 + 2*k^2) / (2*cos (π/8))

private def octTiltD : ℝ := 1 / (2*cos (π/8))
private def octTiltH (k : ℝ) : ℝ := octTiltRadius k / √2
private def octTiltV (k : ℝ) : ℝ := k * octTiltD

private lemma octTiltD_pos : 0 < octTiltD := div_pos (by norm_num) (mul_pos (by norm_num) c8_pos)

private lemma octTiltD_cos : octTiltD * cos (π/8) = 1/2 := by
  unfold octTiltD
  rw [one_div_mul_eq_div, mul_comm (2 : ℝ), div_mul_cancel_left₀ c8_pos.ne', one_div]

private lemma octTiltR_pos (k : ℝ) : 0 < octTiltRadius k := by
  unfold octTiltRadius
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos (by norm_num) c8_pos)

private lemma octTiltH_pos (k : ℝ) : 0 < octTiltH k := by
  unfold octTiltH; exact div_pos (octTiltR_pos k) (by positivity)

/-- The tilted regular octagon in `x-y+2k(z-1/2)=0`, in the orientation
shown in `fig:octagon-tilts`. -/
def octTiltPoly (k : ℝ) : RegPoly 8 :=
  RegPoly.ofFrame 8 ![1/2,1/2,1/2] ![octTiltH k,octTiltH k,0]
    ![-octTiltV k,octTiltV k,octTiltD] (octTiltRadius k) (octTiltR_pos k)
    (by
      simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hh : (octTiltH k)^2 = (octTiltRadius k)^2/2 := by
        unfold octTiltH; rw [div_pow,sqrt2_sq]
      nlinarith only [hh])
    (by
      have hr : octTiltRadius k = √(1+2*k^2)*octTiltD := by
        unfold octTiltRadius octTiltD; ring
      simp [dot,octTiltV,hr,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+2*k^2)]
      ring)
    (by simp [dot] <;> ring) (π/8)

private lemma octTilt_vertex (k : ℝ) (j : ℤ) (i : Fin 3) :
    let θ := RegPoly.angle 8 j + π/8
    (octTiltPoly k).vertex j i =
      (1/2 : ℝ) + cos θ * (![octTiltH k,octTiltH k,0] : Pt) i +
      sin θ * (![-octTiltV k,octTiltV k,octTiltD] : Pt) i := by
  rw [octTiltPoly,RegPoly.ofFrame_vertex]
  fin_cases i <;> rfl

/-- The wall expression from the appendix is exactly twice the largest
horizontal displacement of the tilted octagon from the cube centre. -/
def octWall (k : ℝ) : ℝ := √(1+2*k^2)/√2 + k*tan (π/8)

set_option maxHeartbeats 500000 in
theorem octagon_tilt_geometry {k : ℝ} (hk : 0 ≤ k) :
    (∀ j, let p := (octTiltPoly k).vertex j; p 0 - p 1 + 2*k*(p 2-1/2) = 0) ∧
    ((octTiltPoly k).vertex 1 2 = 1 ∧ (octTiltPoly k).vertex 2 2 = 1 ∧
      (octTiltPoly k).vertex 5 2 = 0 ∧ (octTiltPoly k).vertex 6 2 = 0) ∧
    ((∀ j, InCube ((octTiltPoly k).vertex j)) ↔ octWall k ≤ 1) ∧
    (octWall k = 1 ↔ (∀ j, InCube ((octTiltPoly k).vertex j)) ∧ ∀ (i : Fin 3), i ≠ 2 → ∀ b : Bool,
      ∃ j : ℤ, (octTiltPoly k).vertex j i = (Face.mk i b).level) := by
  have hs := s8_pos; have hc := c8_pos
  have scl : sin (π/8) ≤ cos (π/8) := by rw [c8_eq]; nlinarith [Real.sqrt_nonneg 2]
  have hv0 : 0 ≤ octTiltV k := mul_nonneg hk octTiltD_pos.le
  have hH := octTiltH_pos k
  have hvH : octTiltV k ≤ octTiltH k := by
    have hsqrt : k*√2 ≤ √(1+2*k^2) := by
      have hh : 0 ≤ k*√2 := by positivity
      rw [← Real.sqrt_sq hh]
      apply Real.sqrt_le_sqrt
      rw [mul_pow,sqrt2_sq]; linarith
    have hsqrt' := (le_div_iff₀ (by positivity : (0:ℝ) < √2)).mpr hsqrt
    have he : octTiltH k = (√(1+2*k^2)/√2)*octTiltD := by
      unfold octTiltH octTiltRadius octTiltD; ring
    rw [he,octTiltV]
    exact mul_le_mul_of_nonneg_right hsqrt' octTiltD_pos.le
  let A := octTiltH k * cos (π/8) + octTiltV k * sin (π/8)
  have a_wall : 2*A = octWall k := by
    dsimp [A,octWall,octTiltH,octTiltRadius,octTiltV,octTiltD]
    rw [tan_eq_sin_div_cos]
    field_simp
  have pos := octTiltD_pos
  have dc := octTiltD_cos
  have p1 := mul_nonneg hH.le hs.le
  have p2 := mul_nonneg hv0 hc.le
  have p3 := mul_nonneg hH.le hc.le
  have p4 := mul_nonneg hv0 hs.le
  have p5 := mul_nonneg pos.le hs.le
  have p6 : octTiltD * sin (π/8) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left scl pos.le]
  have swap : octTiltH k * sin (π/8) + octTiltV k * cos (π/8) ≤ A := by
    dsimp [A]; nlinarith [mul_nonneg (sub_nonneg.mpr hvH) (sub_nonneg.mpr scl)]
  have horizontal (j : ℤ) (i : Fin 3) (hi : i ≠ 2) :
      1/2-A ≤ (octTiltPoly k).vertex j i ∧ (octTiltPoly k).vertex j i ≤ 1/2+A := by
    rw [(octTiltPoly k).vertex_emod (by decide) j]
    simp only [Nat.cast_ofNat]
    have hcases := oct_cases (j := j%8) (by omega) (by omega)
    rw [octTilt_vertex k (j%8) i]
    rcases hcases with e | e | e | e | e | e | e | e <;> rw [e] <;>
      simp only [octU0,octU1,octU2,octU3,octU4,octU5,octU6,octU7] <;>
      rcases fin3_cases i with rfl | rfl | rfl <;>
      first | contradiction | (
        simp [-cos_pi_div_eight,-sin_pi_div_eight]
        simp only [A] at swap ⊢
        constructor <;> linarith only [swap,p1,p2,p3,p4])
  have vertical (j : ℤ) : 0 ≤ (octTiltPoly k).vertex j 2 ∧ (octTiltPoly k).vertex j 2 ≤ 1 := by
    rw [(octTiltPoly k).vertex_emod (by decide) j]
    simp only [Nat.cast_ofNat]
    have hcases := oct_cases (j := j%8) (by omega) (by omega)
    rw [octTilt_vertex k (j%8) 2]
    rcases hcases with e | e | e | e | e | e | e | e <;> rw [e] <;>
      simp only [octU0,octU1,octU2,octU3,octU4,octU5,octU6,octU7] <;>
      simp [-cos_pi_div_eight,-sin_pi_div_eight] <;> constructor <;> linarith
  have w0 : (octTiltPoly k).vertex 7 0 = 1/2+A := by
    rw [octTilt_vertex,octU7.1,octU7.2]; simp [A,-cos_pi_div_eight,-sin_pi_div_eight]; ring
  have w1 : (octTiltPoly k).vertex 0 1 = 1/2+A := by
    rw [octTilt_vertex,octU0.1,octU0.2]; simp [A,-cos_pi_div_eight,-sin_pi_div_eight]; ring
  have w2 : (octTiltPoly k).vertex 3 0 = 1/2-A := by
    rw [octTilt_vertex,octU3.1,octU3.2]; simp [A,-cos_pi_div_eight,-sin_pi_div_eight]; ring
  have w3 : (octTiltPoly k).vertex 4 1 = 1/2-A := by
    rw [octTilt_vertex,octU4.1,octU4.2]; simp [A,-cos_pi_div_eight,-sin_pi_div_eight]; ring
  have fit : (∀ j, InCube ((octTiltPoly k).vertex j)) ↔ octWall k ≤ 1 := by
    constructor
    · intro h
      have h' := (h 7 0).2
      rw [w0] at h'
      linarith
    · intro h j i
      by_cases e : i = 2
      · subst i; exact vertical j
      · obtain ⟨lo,hi⟩ := horizontal j i e
        constructor <;> linarith
  refine ⟨?_,?_,fit,?_⟩
  · intro j
    simp only [octTilt_vertex,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,octTiltV]
    ring
  · refine ⟨?_,?_,?_,?_⟩ <;> rw [octTilt_vertex] <;>
      simp only [octU1,octU2,octU5,octU6] <;> simp [-cos_pi_div_eight,-sin_pi_div_eight] <;> linarith
  · constructor
    · intro h
      refine ⟨fit.mpr h.le, fun i hi b => ?_⟩
      have ha : A = 1/2 := by linarith
      rcases fin3_cases i with rfl | rfl | rfl
      · cases b
        · exact ⟨3,by rw [w2,ha]; norm_num [Face.level]⟩
        · exact ⟨7,by rw [w0,ha]; norm_num [Face.level]⟩
      · cases b
        · exact ⟨4,by rw [w3,ha]; norm_num [Face.level]⟩
        · exact ⟨0,by rw [w1,ha]; norm_num [Face.level]⟩
      · exact (hi rfl).elim
    · rintro ⟨hfit,h⟩
      have cap := fit.mp hfit
      obtain ⟨j,hj⟩ := h 0 (by decide) true
      have h' := (horizontal j 0 (by decide)).2
      rw [hj] at h'; norm_num [Face.level] at h'
      linarith

/-- The six vertices, in cyclic order, of `x+y+z=1+t` for `0<t<1`. -/
def diagonalHexVertices (t : ℝ) : Fin 6 → Pt :=
  ![![1,t,0],![t,1,0],![0,1,t],![0,t,1],![t,0,1],![1,0,t]]

set_option maxHeartbeats 800000 in
/-- The entire diagonal section, with both its rotational symmetry and the
cosine of every interior angle. -/
theorem diagonal_hexagon_geometry {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    planeSection 1 (1+t) = convexHull ℝ (Set.range (diagonalHexVertices t)) ∧
    (∀ p : Pt, p ∈ planeSection 1 (1+t) ↔ (![p 2,p 0,p 1] : Pt) ∈ planeSection 1 (1+t)) ∧
    ∀ i : Fin 6,
      let p := diagonalHexVertices t i
      let w := diagonalHexVertices t (i-1)
      let q := diagonalHexVertices t (i+1)
      dot (w-p) (q-p) = -(eDist w p * eDist q p)/2 := by
  have verts (j : Fin 6) : diagonalHexVertices t j ∈ planeSection 1 (1+t) := by
    fin_cases j <;> refine ⟨?_,?_⟩
    all_goals first
      | (intro i; fin_cases i <;> norm_num [diagonalHexVertices] <;> exact ⟨ht0.le,ht1.le⟩)
      | (simp [dot,diagonalHexVertices] <;> ring)
  have above : (planeSection 1 (1+t)).extremePoints ℝ ⊆ Set.range (diagonalHexVertices t) := by
    intro p hp
    obtain ⟨i,j,hij,hi,hj⟩ := planeSection_extreme_two_walls hp
    obtain ⟨hc, hs⟩ := hp.1
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp [dot] at hs
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | contradiction | (
        rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        first | linarith
              | (refine ⟨0, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith)
              | (refine ⟨1, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith)
              | (refine ⟨2, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith)
              | (refine ⟨3, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith)
              | (refine ⟨4, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith)
              | (refine ⟨5, ?_⟩; funext i; fin_cases i <;> simp [diagonalHexVertices] <;> linarith))
  refine ⟨?_,?_,?_⟩
  · refine (?_ : planeSection 1 (1+t) ⊆ _).antisymm
      (convexHull_min (Set.range_subset_iff.mpr verts) (convex_planeSection 1 _))
    rw [← closure_convexHull_extremePoints (compact_planeSection 1 _) (convex_planeSection 1 _)]
    exact closure_minimal (convexHull_mono above) ((Set.finite_range _).isClosed_convexHull ℝ)
  · intro p
    constructor <;> rintro ⟨hc,he⟩ <;> constructor
    · intro i; fin_cases i
      · exact hc 2
      · exact hc 0
      · exact hc 1
    · simp [dot] at he ⊢; linarith
    · intro i; fin_cases i
      · exact hc 1
      · exact hc 2
      · exact hc 0
    · simp [dot] at he ⊢; linarith
  · have st : √(2*t^2) = √2*t := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq ht0.le]
    have so : √(2*(1-t)^2) = √2*(1-t) := by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by linarith)]
    have et : √(t^2*2) = √2*t := by convert st using 2 <;> ring
    have eo : √(2-t*4+t^2*2) = √2*(1-t) := by convert so using 2 <;> ring
    have cases : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    intro i
    rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [eDist,sqDist,dot,diagonalHexVertices,Pi.sub_apply]
      norm_num
      ring_nf
      rw [et,eo]
      linear_combination (t*(1-t)/2)*sqrt2_sq

set_option maxHeartbeats 800000 in
/-- The plane of an inscribed nonagon, after permuting and reflecting cube
coordinates, is diagonal and strictly between levels 1 and 2. -/
theorem nonagon_diagonal_section {P : RegPoly 9} (hP : Inscribed P) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ v : Fin 3 → ℝ, ∃ t : ℝ,
      (∀ i, v i = 0 ∨ v i = 1) ∧ 0 < t ∧ t < 1 ∧
      ∀ j, (fun i => v i + (1-2*v i)*P.vertex j (σ i)) ∈ planeSection 1 (1+t) := by
  obtain ⟨k,σ,v,hv,hpat⟩ := nonagon_face_pattern hP
  let C := cos (π/9)
  have clo : 1/2 < C := by
    dsimp [C]
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  have chi : C ≤ 1 := cos_le_one _
  let M := 1/(1+C)
  have cp : 0 < 1+C := by linarith
  have mp : 0 < M := div_pos (by norm_num) cp
  have cm : M*(1+C) = 1 := div_mul_cancel₀ _ cp.ne'
  have hc1 : 1 < 3*M*C := by nlinarith [mul_pos mp (show 0 < 2*C-1 by linarith)]
  have hc2 : 3*M*C < 2 := by nlinarith [mul_pos mp (show 0 < 2-C by linarith)]
  let θ := edgeAngle 9 k
  have param (i : Fin 3) (j : ℤ) : v i+(1-2*v i)*P.vertex j (σ i) =
      M*C - M*cos (RegPoly.angle 9 j - (θ + 2*π*i.val/3)) := by
    let l := k+3*(i.val : ℤ)
    have p0 : P.vertex l (σ i) = v i := (hpat i l).1.mpr (by change (l-l)%9 = 0 ∨ _; omega)
    have p1 : P.vertex (l+1) (σ i) = v i := (hpat i (l+1)).1.mpr (by change (l+1-l)%9 = 0 ∨ _; omega)
    have p5 : P.vertex (l+5) (σ i) = 1-v i := (hpat i (l+5)).2.mpr (by change (l+5-l)%9 = 5; omega)
    let f : Face := ⟨σ i, if v i=0 then false else true⟩
    have hf : f.level = v i := by rcases hv i with h | h <;> simp [f,Face.level,h]
    have nonconst : ¬ (P.a (σ i) = 0 ∧ P.b (σ i) = 0) := by
      intro he
      rw [RegPoly.vertex_apply,he.1,he.2] at p0 p5
      rcases hv i with h | h <;> rw [h] at p0 p5 <;> linarith
    obtain ⟨r,_,a,b,level⟩ := side_face_row (by decide) (show SideOnFace P l f from
      ⟨⟨inCube_vertex hP _,p0.trans hf.symm⟩,⟨inCube_vertex hP _,p1.trans hf.symm⟩,nonconst⟩)
    change P.a (σ i) = _ at a; change P.b (σ i) = _ at b
    change f.level = P.c (σ i)+r*C at level
    rw [hf] at level
    have vertex (j : ℤ) : P.vertex j (σ i) = P.c (σ i)+r*cos (RegPoly.angle 9 j-edgeAngle 9 l) := by
      rw [RegPoly.vertex_apply,a,b,cos_sub]; ring
    rw [vertex, show RegPoly.angle 9 (l+5)-edgeAngle 9 l = π by
      unfold edgeAngle RegPoly.angle; push_cast; ring,cos_pi] at p5
    have row : (1-2*v i)*r = -M := by
      have hh : ((1-2*v i)*r+M)*(1+C) = 0 := by
        rcases hv i with h | h <;> rw [h] at level p5 ⊢ <;> nlinarith only [level,p5,cm]
      exact (add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hh).resolve_right (by linarith)))
    have center : v i+(1-2*v i)*P.c (σ i) = M*C := by
      have h : v i*(1-v i) = 0 := by rcases hv i with h | h <;> rw [h] <;> norm_num
      linear_combination -(1-2*v i)*level - C*row + 2*h
    have phase : edgeAngle 9 l = θ+2*π*i.val/3 := by
      unfold θ l edgeAngle RegPoly.angle; push_cast; ring
    rw [vertex,phase]
    linear_combination center + cos (RegPoly.angle 9 j-(θ+2*π*i.val/3))*row
  refine ⟨σ,v,3*M*C-1,hv,by linarith,by linarith,fun j => ⟨?_,?_⟩⟩
  · intro i
    have h := inCube_vertex hP j (σ i)
    dsimp
    rcases hv i with h' | h' <;> rw [h'] <;> constructor <;> linarith [h.1,h.2]
  · have e0 := param 0 j; have e1 := param 1 j; have e2 := param 2 j
    simp only [dot,Pi.one_apply,one_mul]
    rw [e0,e1,e2]
    have sum := cos_add_cos_add_cos (RegPoly.angle 9 j-θ-4*π/3)
    have ph0 : RegPoly.angle 9 j - (θ + 2*π*(0 : Fin 3).val/3) = RegPoly.angle 9 j-θ := by norm_num <;> ring
    have ph1 : RegPoly.angle 9 j - (θ + 2*π*(1 : Fin 3).val/3) = RegPoly.angle 9 j-θ-2*π/3 := by norm_num <;> ring
    have ph2 : RegPoly.angle 9 j - (θ + 2*π*(2 : Fin 3).val/3) = RegPoly.angle 9 j-θ-4*π/3 := by norm_num <;> ring
    rw [ph0,ph1,ph2]
    rw [show RegPoly.angle 9 j-θ-4*π/3+2*π/3 = RegPoly.angle 9 j-θ-2*π/3 by ring,
      show RegPoly.angle 9 j-θ-4*π/3+4*π/3 = RegPoly.angle 9 j-θ by ring] at sum
    linear_combination -M*sum

/-! ### Geometry and angle in the figures -/

/-- The apex angle of the square's enclosing triangle in `fig:polygons-in-triangles`. -/
theorem square_triangle_apex :
    let a : Pt := ![-1,0,0]
    let b : Pt := ![1,0,0]
    let c : Pt := ![0,3,0]
    arccos (dot (a-c) (b-c) / (eDist a c * eDist b c)) = arccos (4/5) := by
  dsimp
  congr 1
  norm_num [dot, eDist, sqDist]

private def figPentR : ℝ := 6/(5+√5)

private def figPentagon : RegPoly 5 where
  c := ![0,figPentR,0]
  a := ![0,-figPentR,0]
  b := ![figPentR,0,0]
  R := figPentR
  R_pos := by unfold figPentR; positivity
  a_sq := by simp [dot,pow_two]
  b_sq := by simp [dot,pow_two]
  ab := by simp [dot]

set_option maxHeartbeats 500000 in
/-- The regular pentagon of `fig:polygons-in-triangles` lies in the stated triangle. Its two
wall contacts are full sides, and vertex zero lies on the base. The last two
equalities give the apex and base angles using unit direction vectors. -/
theorem pentagon_triangle :
    let α := π/10
    let p := figPentagon.vertex
    let right := fun j => cos α*p j 0+sin α*p j 1
    let left := fun j => -cos α*p j 0+sin α*p j 1
    (∀ j, 0 ≤ p j 1 ∧ right j ≤ 3*sin α ∧ left j ≤ 3*sin α) ∧
    p 0 1 = 0 ∧ right 1 = 3*sin α ∧ right 2 = 3*sin α ∧
    left (-1) = 3*sin α ∧ left (-2) = 3*sin α ∧
    arccos (dot ![sin α,-cos α,0] ![-sin α,-cos α,0]) = π/5 ∧
    arccos (dot ![-1,0,0] ![-sin α,cos α,0]) = 2*π/5 := by
  intro α p right left
  let R := figPentR
  have Rpos : 0 < R := figPentagon.R_pos
  have v0 (j : ℤ) : p j 0 = R*sin (RegPoly.angle 5 j) := by
    simp [p,RegPoly.vertex_apply,figPentagon,R] <;> ring
  have v1 (j : ℤ) : p j 1 = R*(1-cos (RegPoly.angle 5 j)) := by
    simp [p,RegPoly.vertex_apply,figPentagon,R] <;> ring
  have proj (j : ℤ) : right j = R*(sin α+sin (RegPoly.angle 5 j-α)) := by
    dsimp only [right]; rw [v0,v1,sin_sub]; ring
  have sym (j : ℤ) : left j = right (-j) := by
    dsimp only [left,right]; rw [v0,v1,v0,v1]
    have e : RegPoly.angle 5 (-j) = -RegPoly.angle 5 j := by unfold RegPoly.angle; push_cast; ring
    rw [e,cos_neg,sin_neg]; ring
  have phase (j : ℤ) : sin (RegPoly.angle 5 j-α) = cos (2*π*((j : ℝ)-3/2)/5) := by
    rw [← cos_pi_div_two_sub, ← cos_neg]
    congr 1; unfold α RegPoly.angle; ring
  have bound (j : ℤ) : sin (RegPoly.angle 5 j-α) ≤ cos (π/5) := by
    rw [phase]
    exact cos_le_of_half (n := 5) (by decide) (k := j-2) (by push_cast; ring)
  have sinval : sin α = (√5-1)/4 := by
    rw [← cos_pi_div_two_sub, show π/2-α = 2*π/5 by dsimp [α]; ring,cos_two_pi_div_five]
  have wall : R*(sin α+cos (π/5)) = 3*sin α := by
    rw [sinval,cos_pi_div_five]
    unfold R figPentR
    field_simp
    linear_combination (-3)*sqrt5_sq
  have hit1 : right 1 = 3*sin α := by
    rw [proj,phase,← wall]; push_cast
    rw [show 2*π*(1-3/2)/5 = -(π/5) by ring,cos_neg]
  have hit2 : right 2 = 3*sin α := by
    rw [proj,phase,← wall]; push_cast
    rw [show 2*π*(2-3/2)/5 = π/5 by ring]
  have rin (j : ℤ) : right j ≤ 3*sin α := by
    rw [proj,← wall]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (bound j)) Rpos.le
  refine ⟨fun j => ⟨?_,rin j, by rw [sym]; exact rin _⟩,?_,hit1,hit2,?_,?_,?_⟩
  · rw [v1]; exact mul_nonneg Rpos.le (sub_nonneg.mpr (cos_le_one _))
  · rw [v1,angle_zero,cos_zero,sub_self,mul_zero]
  · simpa only [sym,neg_neg] using hit1
  · simpa only [sym,neg_neg] using hit2
  · constructor
    · have e : dot ![sin α,-cos α,0] ![-sin α,-cos α,0] = cos (π/5) := by
        rw [show π/5 = 2*α by dsimp [α]; ring,cos_two_mul]
        simp [dot]; linear_combination -sin_sq_add_cos_sq α
      rw [e,arccos_cos (by positivity) (by linarith [pi_pos])]
    · have e : dot ![-1,0,0] ![-sin α,cos α,0] = cos (2*π/5) := by
        rw [show 2*π/5 = π/2-α by dsimp [α]; ring,cos_pi_div_two_sub]
        simp [dot]
      rw [e,arccos_cos (by positivity) (by linarith [pi_pos])]

set_option maxHeartbeats 800000 in
/-- The angle parameter of the octagon tilt rounds to 30.94 degrees. -/
theorem octagon_tilt_angle :
    let θ := arctan (√2*(cos (π/8)-1/2))
    30.935 < θ*180/π ∧ θ*180/π < 30.945 := by
  intro θ
  let x := √2*(cos (π/8)-1/2)
  let y := (√3 : ℝ)⁻¹
  let u := (x-y)/(1+x*y)
  have rt2 : 1.41421 < √2 ∧ √2 < 1.41422 := by
    constructor <;> nlinarith [sqrt2_sq,Real.sqrt_nonneg 2]
  have c8sq : cos (π/8)^2 = (2+√2)/4 := by
    linarith [sin_sq_add_cos_sq (π/8),s8_sq]
  have cr : 0.92387 < cos (π/8) ∧ cos (π/8) < 0.92389 := by
    constructor <;> nlinarith [rt2.1,rt2.2,c8sq,c8_pos]
  have xb : 0.59943 < x ∧ x < 0.59948 := by
    change 0.59943 < √2*(cos (π/8)-1/2) ∧ √2*(cos (π/8)-1/2) < 0.59948
    constructor
    · have h := mul_lt_mul rt2.1 (show 0.42387 ≤ cos (π/8)-1/2 by linarith [cr.1])
        (by norm_num : (0:ℝ) < 0.42387) (Real.sqrt_nonneg 2)
      linarith
    · have h := mul_lt_mul rt2.2 (show cos (π/8)-1/2 ≤ 0.42389 by linarith [cr.2])
        (by linarith [cr.1] : 0 < cos (π/8)-1/2) (by norm_num : (0:ℝ) ≤ 1.41422)
      linarith
  have y0 : 0 < y := inv_pos.mpr (by positivity)
  have ysq : y^2=1/3 := by dsimp [y]; rw [inv_pow,sqrt3_sq]; norm_num
  have yb : 0.57734 < y ∧ y < 0.57736 := by constructor <;> nlinarith
  have x0 : 0 < x := by linarith [xb.1]
  have den : 0 < 1+x*y := by positivity
  have xylo := mul_le_mul xb.1.le yb.1.le (by norm_num : (0:ℝ) ≤ 0.57734) x0.le
  have xyhi := mul_le_mul xb.2.le yb.2.le y0.le (by norm_num : (0:ℝ) ≤ 0.59948)
  have ub : 0.01638 < u ∧ u < 0.01646 := by
    dsimp only [u]
    constructor
    · rw [lt_div_iff₀ den]
      nlinarith only [xb.1,yb.2,xyhi]
    · rw [div_lt_iff₀ den]
      nlinarith only [xb.2,yb.1,xylo]
  have lo : tan 0.01635 < u := by
    have hcos : 0 < cos 0.01635 := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_d2],by linarith [pi_gt_d2]⟩
    rw [tan_eq_sin_div_cos,div_lt_iff₀ hcos]
    have b := sin_lt (show 0 < (0.01635:ℝ) by norm_num)
    have c := one_sub_sq_div_two_le_cos (x := (0.01635:ℝ))
    have q := mul_lt_mul_of_pos_right ub.1 hcos
    linarith
  have hi : u < tan 0.01648 := by
    have hcos : 0 < cos 0.01648 := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_d2],by linarith [pi_gt_d2]⟩
    rw [tan_eq_sin_div_cos,lt_div_iff₀ hcos]
    have b := sin_gt_sub_cube (show 0 < (0.01648:ℝ) by norm_num)
    have c := mul_le_of_le_one_right (by linarith [ub.1] : 0 ≤ u) (cos_le_one 0.01648)
    linarith [ub.2]
  have alo := arctan_strictMono lo
  have ahi := arctan_strictMono hi
  rw [arctan_tan (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2])] at alo ahi
  have add := arctan_add (x := x) (y := -y) (by nlinarith [mul_pos x0 y0])
  rw [arctan_neg,show arctan y = π/6 from arctan_inv_sqrt_three] at add
  have eq : θ = π/6 + arctan u := by
    change arctan x = _
    change arctan x + -(π/6) = arctan ( (x + -y) / (1-x*(-y))) at add
    rw [show (x + -y)/(1-x*(-y)) = u by dsimp [u]; ring] at add
    linarith
  constructor
  · rw [lt_div_iff₀ pi_pos,eq]
    linarith [pi_lt_d4]
  · rw [div_lt_iff₀ pi_pos,eq]
    linarith [pi_gt_d4]

/-! ### The pentagonal section at the corner contact -/

private lemma planeSection_extreme_of_two_walls {u p : Pt} {h : ℝ}
    (hu : ∀ i, u i ≠ 0) (hp : p ∈ planeSection u h)
    (i j : Fin 3) (hij : i ≠ j) (hi : Lv (p i)) (hj : Lv (p j)) :
    p ∈ (planeSection u h).extremePoints ℝ := by
  refine ⟨hp,?_⟩
  intro x hx y hy hseg
  have fixed (k : Fin 3) (hk : Lv (p k)) : x k=p k := by
    rcases hk with hz | ho
    · have hf : OnFace ⟨k,false⟩ p := ⟨hp.1,hz⟩
      exact ((onFace_of_openSegment hx.1 hy.1 hseg).mp hf).1.2.trans hz.symm
    · have hf : OnFace ⟨k,true⟩ p := ⟨hp.1,ho⟩
      exact ((onFace_of_openSegment hx.1 hy.1 hseg).mp hf).1.2.trans ho.symm
  have eq : dot u x=dot u p := hx.2.trans hp.2.symm
  have ei := fixed i hi; have ej := fixed j hj
  funext k
  by_cases hki : k=i
  · simpa only [hki] using ei
  by_cases hkj : k=j
  · simpa only [hkj] using ej
  apply mul_left_cancel₀ (hu k)
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first | contradiction | (simp only [dot,ei,ej] at eq; linarith only [eq])

/-- The corners of the tilted section at the ceiling-corner contact. -/
def tiltedCornerVertices (h : ℝ) : Fin 5 → Pt :=
  ![![0,0,1], ![1,0,(h-1)/h], ![1,h-1,0], ![h-1,1,0], ![0,1,(h-1)/h]]

set_option maxHeartbeats 1000000 in
/-- At the contact the complete section has exactly five extreme points. -/
theorem tilted_corner_section_geometry {h : ℝ} (h1 : 1 < h) (h2 : h < 2) :
    (planeSection ![1,1,h] h).extremePoints ℝ = Set.range (tiltedCornerVertices h) ∧
    Function.Injective (tiltedCornerVertices h) := by
  have hp : 0 < h := by linarith
  have t0 : 0 < h-1 := by linarith
  have t1 : h-1 < 1 := by linarith
  have q0 : 0 < (h-1)/h := div_pos t0 hp
  have q1 : (h-1)/h < 1 := (div_lt_one hp).mpr (by linarith)
  have qmul : h*((h-1)/h) = h-1 := by field_simp
  have ne : ∀ i : Fin 3, (![1,1,h] : Pt) i ≠ 0 := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hp.ne']
  have c5 : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  refine ⟨?_,?_⟩
  · ext p; constructor
    · intro e
      obtain ⟨i,j,hij,hi,hj⟩ := planeSection_extreme_two_walls e
      obtain ⟨hc,hs⟩ := e.1
      have h0 := hc 0; have h1' := hc 1; have h2' := hc 2
      have h3 := mul_nonneg hp.le h2'.1
      simp [dot] at hs
      have q : p 0+p 1=1 → p 2=(h-1)/h := by
        intro s; apply (eq_div_iff hp.ne').mpr; linarith
      have top : p 0+p 1=0 → p 2=1 := by
        intro s; apply mul_left_cancel₀ hp.ne'; linarith only [hs,s]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        first | contradiction | (
          rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi,hj] at hs <;>
          first
          | nlinarith only [hs,hi,hj,h1,h2,h0.1,h0.2,h1'.1,h1'.2,h3]
          | (refine ⟨0,?_⟩; funext l; fin_cases l <;> simp [tiltedCornerVertices] <;>
             first | linarith only [hs,hi,hj,h0.1,h1'.1] | exact (top (by linarith only [hi,hj])).symm)
          | (refine ⟨1,?_⟩; funext l; fin_cases l <;> simp [tiltedCornerVertices] <;>
             first | linarith only [hi,hj] | exact (q (by linarith only [hi,hj])).symm)
          | (refine ⟨2,?_⟩; funext l; fin_cases l <;> simp [tiltedCornerVertices] <;>
             nlinarith only [hs,hi,hj])
          | (refine ⟨3,?_⟩; funext l; fin_cases l <;> simp [tiltedCornerVertices] <;>
             nlinarith only [hs,hi,hj])
          | (refine ⟨4,?_⟩; funext l; fin_cases l <;> simp [tiltedCornerVertices] <;>
             first | linarith only [hi,hj] | exact (q (by linarith only [hi,hj])).symm))
    · rintro ⟨i,rfl⟩
      have mem : tiltedCornerVertices h i ∈ planeSection ![1,1,h] h := by
        rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_,?_⟩
        all_goals first
          | (intro l; fin_cases l <;> norm_num [tiltedCornerVertices] <;>
            first | exact ⟨q0.le,q1.le⟩ | (constructor <;> linarith only [h1,h2,t0,t1]))
          | (simp [dot,tiltedCornerVertices] <;> linarith only [qmul])
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact planeSection_extreme_of_two_walls ne mem 0 1 (by decide) (Or.inl rfl) (Or.inl rfl)
      · exact planeSection_extreme_of_two_walls ne mem 0 1 (by decide) (Or.inr rfl) (Or.inl rfl)
      · exact planeSection_extreme_of_two_walls ne mem 0 2 (by decide) (Or.inr rfl) (Or.inl rfl)
      · exact planeSection_extreme_of_two_walls ne mem 1 2 (by decide) (Or.inr rfl) (Or.inl rfl)
      · exact planeSection_extreme_of_two_walls ne mem 0 1 (by decide) (Or.inl rfl) (Or.inr rfl)
  · intro i j e
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [tiltedCornerVertices] at e0 <;> simp [tiltedCornerVertices] at e1 <;>
        simp [tiltedCornerVertices] at e2 <;> linarith)

/-- The unique corner contact occurs in a pentagonal section. -/
theorem tilted_pentagon_corner_section :
    ∃ r : ℝ, tpR0 < r ∧ r ≤ tpRmax ∧ 0.4925 < r ∧ r < 0.4935 ∧
      (planeSection ![1,1,tpSlope r] (tpHeight r)).extremePoints ℝ =
        Set.range (tiltedCornerVertices (tpHeight r)) ∧ Function.Injective (tiltedCornerVertices (tpHeight r)) := by
  obtain ⟨r,r0,r1,lo,hi,mem,_⟩ := tilted_pentagon_corner_unique
  have hs : tpSlope r=tpHeight r := by simpa [planeSection,dot,InCube] using mem.2
  have h1 : 1 < tpHeight r := by
    unfold tpHeight
    nlinarith [mul_pos (sub_pos.mpr phi_bounds.1) (show 0 < 1-r by linarith)]
  have h2 : tpHeight r < 2 := by
    unfold tpHeight
    nlinarith [mul_pos (sub_pos.mpr phi_bounds.2) (show 0 < 1-r by linarith)]
  exact ⟨r,r0,r1,lo,hi,by rw [hs]; exact tilted_corner_section_geometry h1 h2⟩

/-! ### Certificates for displayed decimals -/

/-- Strict half-unit rounding interval for a decimal displayed to three places. -/
def RoundsToThree (value displayed : ℝ) : Prop :=
  displayed-0.0005 < value ∧ value < displayed+0.0005

private lemma sq_range_sqrt {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hlo : a^2 < x) (hhi : x < b^2) : a < √x ∧ √x < b :=
  ⟨(Real.lt_sqrt ha).mpr hlo, (Real.sqrt_lt' hb).mpr hhi⟩

private lemma numeric_sqrt2 : 1.4142135 < √2 ∧ √2 < 1.4142136 :=
  sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma numeric_c7 : 0.90096886 < c7 ∧ c7 < 0.90096888 := by
  obtain ⟨lo,hi⟩ := c7_bounds
  have h := c7_cubic
  have gap {a : ℝ} (ha : 0.9 ≤ a) (ha' : a ≤ 0.91) :
      0 < 8*(c7^2+c7*a+a^2)-4*(c7+a)-4 := by
    have c2 : 0.81 ≤ c7^2 := by nlinarith [mul_nonneg (show 0 ≤ c7-0.9 by linarith) (show 0 ≤ c7+0.9 by linarith)]
    have ca : 0.81 ≤ c7*a := by nlinarith [mul_nonneg (show 0 ≤ c7-0.9 by linarith) (show 0 ≤ a-0.9 by linarith)]
    have a2 : 0.81 ≤ a^2 := by nlinarith [mul_nonneg (show 0 ≤ a-0.9 by linarith) (show 0 ≤ a+0.9 by linarith)]
    linarith
  constructor
  · by_contra e; push Not at e
    have prod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e)
      (gap (a := 0.90096886) (by norm_num) (by norm_num)).le
    nlinarith only [h,prod]
  · by_contra e; push Not at e
    have prod := mul_nonneg (sub_nonneg.mpr e)
      (gap (a := 0.90096888) (by norm_num) (by norm_num)).le
    nlinarith only [h,prod]

private lemma heptagon_rounding :
    RoundsToThree sHept4 0.469 ∧ RoundsToThree sHept5 0.505 ∧ RoundsToThree sHept6 0.550 := by
  obtain ⟨cLo,cHi⟩ := numeric_c7
  have c0 := c7_pos
  have csLo : (0.90096886 : ℝ)^2 < c7^2 := by gcongr
  have csHi : c7^2 < (0.90096888 : ℝ)^2 := by gcongr
  have sLo : 0.43388370 < s7 := by nlinarith [s7_sq,s7_pos]
  have sHi : s7 < 0.43388378 := by nlinarith [s7_sq,s7_pos]
  have kLo : 0.97492789 < k14 := by nlinarith [k14_sq,k14_pos]
  have kHi : k14 < 0.97492794 := by nlinarith [k14_sq,k14_pos]
  have cos3 : cos (3*π/7) = 2*c7^2-c7-1/2 := by rw [cos3_7]; linear_combination c7_cubic/2
  have sqrt5b : 1.1056 < √(1+cos (3*π/7)) ∧ √(1+cos (3*π/7)) < 1.1058 := by
    apply sq_range_sqrt (by norm_num) (by norm_num) <;> rw [cos3] <;> nlinarith only [csLo,csHi,cLo,cHi]
  have dEq : hD = 1+3*c7/8-3*c7^2/2 := by
    rw [hD_eq]; linear_combination c7*c7_cubic/8
  have dB : 0.34676494 < √hD ∧ √hD < 0.34676509 := by
    apply sq_range_sqrt (by norm_num) (by norm_num) <;> rw [dEq] <;> nlinarith only [csLo,csHi,cLo,cHi]
  have aEq : (1+c7)*cos (2*π/7) = 3*c7^2-5/4 := by rw [cos2_7]; linear_combination c7_cubic/4
  have aLo : 1.18523464 < (1+c7)*cos (2*π/7) := by rw [aEq]; nlinarith only [csLo]
  have aHi : (1+c7)*cos (2*π/7) < 1.18523478 := by rw [aEq]; nlinarith only [csHi]
  have ckLo : 0.87837965 < c7*k14 := by
    have h := mul_lt_mul cLo kLo.le (by norm_num : (0:ℝ) < 0.97492789) c0.le
    linarith
  have ckHi : c7*k14 < 0.87837975 := by
    have h := mul_lt_mul cHi kHi.le k14_pos (by norm_num : (0:ℝ) ≤ 0.90096888)
    linarith
  have bLo : 0.4485309 < heptRoot := by
    rw [heptRoot_eq,lt_div_iff₀ hA7_pos]
    nlinarith only [aHi,ckLo,dB.2]
  have bHi : heptRoot < 0.4485314 := by
    rw [heptRoot_eq,div_lt_iff₀ hA7_pos]
    nlinarith only [aLo,ckHi,dB.1]
  refine ⟨?_,?_,?_⟩
  · unfold RoundsToThree sHept4
    change 0.469-0.0005 < √(2/c7-2) ∧ √(2/c7-2) < 0.469+0.0005
    apply sq_range_sqrt (by norm_num) (by norm_num)
    · have a : (0.4685^2+2 : ℝ) < 2/c7 := (lt_div_iff₀ c0).mpr (by linarith only [cHi])
      linarith
    · have a : 2/c7 < (0.4695^2+2 : ℝ) := (div_lt_iff₀ c0).mpr (by linarith only [cLo])
      linarith
  · unfold RoundsToThree sHept5
    change 0.505-0.0005 < 2*s7*√(1+cos (3*π/7))/(1+c7) ∧
      2*s7*√(1+cos (3*π/7))/(1+c7) < 0.505+0.0005
    have den : 0 < 1+c7 := by linarith
    have hs0 := mul_lt_mul sLo sqrt5b.1.le (by norm_num : (0:ℝ) < 1.1056) s7_pos.le
    have hs1 := mul_lt_mul sHi sqrt5b.2.le (Real.sqrt_pos.mpr (by linarith [trig7_bounds.2.2.2.2.2.2.1]))
      (by norm_num : (0:ℝ) ≤ 0.43388378)
    rw [lt_div_iff₀ den,div_lt_iff₀ den]
    exact ⟨by nlinarith only [cHi,hs0],by nlinarith only [cLo,hs1]⟩
  · unfold RoundsToThree sHept6
    change 0.550-0.0005 < 2*√2*heptRoot*s7 ∧ 2*√2*heptRoot*s7 < 0.550+0.0005
    have p0 : 0 < heptRoot*s7 := mul_pos (by linarith only [bLo]) s7_pos
    have lo := mul_lt_mul bLo sLo.le (by norm_num : (0:ℝ) < 0.43388370) (by linarith only [bLo] : 0 ≤ heptRoot)
    have hi := mul_lt_mul bHi sHi.le s7_pos (by norm_num : (0:ℝ) ≤ 0.4485314)
    have l := mul_lt_mul numeric_sqrt2.1 lo.le (by norm_num : (0:ℝ) < 0.4485309*0.43388370) (Real.sqrt_nonneg 2)
    have u := mul_lt_mul numeric_sqrt2.2 hi.le p0 (by norm_num : (0:ℝ) ≤ 1.4142136)
    exact ⟨by nlinarith only [l],by nlinarith only [u]⟩

private lemma nonagon_rounding : RoundsToThree sNon 0.432 := by
  let c := cos (π/9)
  have cLo : 0.93 < c := by
    dsimp [c]; nlinarith [one_sub_sq_div_two_le_cos (x := π/9), pi_pos,pi_lt_d4]
  have cHi : c ≤ 1 := cos_le_one _
  have cub : 8*c^3-6*c-1=0 := by
    have eq : cos (3*(π/9)) = 1/2 := by rw [show 3*(π/9) = π/3 by ring,cos_pi_div_three]
    rw [cos_three_mul] at eq
    exact (show 8*c^3-6*c-1=0 by change 8*cos (π/9)^3-6*cos (π/9)-1=0; linarith)
  have cubic_factor {b : ℝ} (hb : 0.93 ≤ b) : 0 < 8*(c^2+c*b+b^2)-6 := by
    have hc2 : 0.93^2 ≤ c^2 := by gcongr
    have hcb : 0.93*0.93 ≤ c*b := mul_le_mul cLo.le hb (by norm_num) (by linarith)
    have hb2 : 0.93^2 ≤ b^2 := by gcongr
    linarith
  have lo : 0.93969 < c := by
    by_contra h; push Not at h
    have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (cubic_factor (b := 0.93969) (by norm_num)).le
    nlinarith only [e,cub]
  have hi : c < 0.93970 := by
    by_contra h; push Not at h
    have e := mul_nonneg (sub_nonneg.mpr h) (cubic_factor (b := 0.93970) (by norm_num)).le
    nlinarith only [e,cub]
  have p : 0 < cos (π/18) := cos_pi_div_pos (n := 18) (by decide)
  have s : 0 < sin (π/18) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hcoe : c=2*cos (π/18)^2-1 := by dsimp [c]; rw [show π/9 = 2*(π/18) by ring,cos_two_mul]
  have hs := sin_sq_add_cos_sq (π/18)
  have e : sNon^2 = 6*(1-c)/(1+c) := by
    unfold sNon; rw [tan_eq_sin_div_cos,mul_pow,sqrt6_sq,div_pow]
    have hcos : cos (π/18)^2=(1+c)/2 := by linarith
    have hsin : sin (π/18)^2=(1-c)/2 := by linarith
    rw [hcos,hsin]
    field_simp [show 1+c ≠ 0 by linarith] <;> ring
  have sp : 0 ≤ sNon := by unfold sNon; rw [tan_eq_sin_div_cos]; positivity
  have d : 0 < 1+c := by linarith
  have L : (0.4315 : ℝ)^2 < 6*(1-c)/(1+c) := (lt_div_iff₀ d).mpr (by linarith only [hi])
  have U : 6*(1-c)/(1+c) < (0.4325 : ℝ)^2 := (div_lt_iff₀ d).mpr (by linarith only [lo])
  unfold RoundsToThree
  rw [← Real.sqrt_sq sp, e]
  exact sq_range_sqrt (by norm_num) (by norm_num) (by convert L using 1 <;> norm_num) (by convert U using 1 <;> norm_num)

private lemma corner_polynomial_bounds : ccPoly 0.4927 < 0 ∧ 0 < ccPoly 0.4928 := by
  have h := phi_sq
  constructor
  · have e : ccPoly 0.4927 = (1648743465288795*phi-2668951861894723)/2500000000000000 := by
      unfold ccPoly; rw [tpG_eq]
      linear_combination (-25735329*(100000000*phi^5+101460000*phi^4-74264671*phi^3+
        27195329*phi^2-47069342*phi+80125987)/2500000000000000)*h
    rw [e]; linarith [phi_tight.2]
  · have e : ccPoly 0.4928 = 4*(25206630645*phi-40688681113)/152587890625 := by
      unfold ccPoly; rw [tpG_eq]
      linear_combination (-401956*(390625*phi^5+396250*phi^4-290136*phi^3+
        106114*phi^2-184022*phi+312717)/152587890625)*h
    rw [e]; linarith [phi_tight.1]

theorem corner_parameter_rounding {r : ℝ} (r0 : tpR0 ≤ r) (r1 : r ≤ tpRmax) (he : tpZ r = ccRHS r) :
    RoundsToThree r 0.493 ∧ RoundsToThree (√2*r) 0.697 := by
  have cont : ContinuousOn ccPoly (Set.Icc 0.4927 0.4928) := by unfold ccPoly tpG; fun_prop
  obtain ⟨t,⟨tlo,thi⟩,ht⟩ : ∃ t ∈ Set.Icc (0.4927 : ℝ) 0.4928, ccPoly t=0 :=
    intermediate_value_Icc (by norm_num) cont ⟨corner_polynomial_bounds.1.le,corner_polynomial_bounds.2.le⟩
  have t0 : tpR0 < t := by linarith [tpR0_bounds.2]
  have t1 : t ≤ tpRmax := by linarith [tpRmax_bounds.1]
  have eq := (ccPoly_iff (by linarith) (by linarith) (tpG_pos t0 t1).le).1.mpr ht
  obtain ⟨a,_,_,_,uniq⟩ := cornerContact
  have hrt : r=t := (uniq r r0 r1 he).trans (uniq t t0.le t1 eq).symm
  subst r
  unfold RoundsToThree
  have x := mul_lt_mul numeric_sqrt2.1 tlo (by norm_num : (0:ℝ) < 0.4927) (Real.sqrt_nonneg 2)
  have y := mul_lt_mul numeric_sqrt2.2 thi (by linarith : 0 < t) (by norm_num : (0:ℝ) ≤ 1.4142136)
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

set_option maxHeartbeats 1000000 in
/-- Certificates for the three-place decimals attached to the exact side-length
and width constants in the paper. -/
theorem displayed_side_rounding :
    RoundsToThree (√2/3) 0.471 ∧ RoundsToThree sOct4 0.414 ∧ RoundsToThree sDodec 0.328 ∧
    RoundsToThree (3*√2/4) 1.061 ∧ RoundsToThree sPentPar 0.687 ∧ RoundsToThree (√2/2) 0.707 ∧
    RoundsToThree sHept4 0.469 ∧ RoundsToThree sHept5 0.505 ∧ RoundsToThree sHept6 0.550 ∧
    RoundsToThree sNon 0.432 ∧ RoundsToThree sPent0 0.626 ∧ RoundsToThree sPentMax 0.774 ∧
    RoundsToThree tau 0.798 ∧ RoundsToThree sOct6 0.483 := by
  obtain ⟨r2lo,r2hi⟩ := numeric_sqrt2
  have s3 : 1.7320508 < √3 ∧ √3 < 1.7320509 := sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s5 : 2.2360679 < √5 ∧ √5 < 2.2360680 := sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s6 : 2.4494897 < √6 ∧ √6 < 2.4494898 := sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s10 : 3.1622776 < √10 ∧ √10 < 3.1622777 := sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s30 : 5.4772255 < √30 ∧ √30 < 5.4772256 := sq_range_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t1 : RoundsToThree (√2/3) 0.471 := by constructor <;> linarith only [r2lo,r2hi]
  have t2 : RoundsToThree sOct4 0.414 := by unfold sOct4; constructor <;> linarith only [r2lo,r2hi]
  have t3 : RoundsToThree sDodec 0.328 := by unfold sDodec; constructor <;> linarith only [r2lo,r2hi,s6.1,s6.2]
  have t4 : RoundsToThree (3*√2/4) 1.061 := by constructor <;> linarith only [r2lo,r2hi]
  have t5 : RoundsToThree sPentPar 0.687 := by
    unfold RoundsToThree sPentPar
    apply sq_range_sqrt (by norm_num) (by norm_num) <;> linarith only [s5.1,s5.2]
  have t6 : RoundsToThree (√2/2) 0.707 := by constructor <;> linarith only [r2lo,r2hi]
  have p0 : RoundsToThree sPent0 0.626 := by
    let a := π/40
    have pa : 0 < a := by dsimp [a]; positivity
    have xlo : 0.078539 < a := by dsimp [a]; linarith [pi_gt_d6]
    have xhi : a < 0.078540 := by dsimp [a]; linarith [pi_lt_d6]
    have x3 : a^3 < (0.07854:ℝ)^3 := by gcongr <;> linarith only [xhi]
    have sl : 0.07845 < sin a := by linarith [sin_gt_sub_cube pa]
    have cr : 0.9876 < cos (π/20) ∧ cos (π/20) < 0.9878 := by
      rw [show π/20=2*a by dsimp [a]; ring,cos_two_mul_eq_one_sub]
      have s := sin_lt pa
      constructor <;> nlinarith
    unfold RoundsToThree sPent0
    have den : 0 < phi*cos (π/20) := mul_pos phi_pos (by linarith [cr.1])
    have dl := mul_lt_mul phi_tight.1 cr.1.le (by norm_num : (0:ℝ) < 0.9876) phi_pos.le
    have du := mul_lt_mul phi_tight.2 cr.2.le (by linarith [cr.1]) (by norm_num : (0:ℝ) ≤ 1.618034)
    rw [lt_div_iff₀ den,div_lt_iff₀ den]
    exact ⟨by linarith only [du],by linarith only [dl]⟩
  have pm : RoundsToThree sPentMax 0.774 := by
    unfold sPentMax
    constructor <;> linarith only [r2lo,r2hi,s6.1,s6.2,s10.1,s10.2,s30.1,s30.2]
  have wt : RoundsToThree tau 0.798 := by
    unfold RoundsToThree tau
    rw [lt_div_iff₀ tau_den_pos,div_lt_iff₀ tau_den_pos]
    exact ⟨by linarith only [r2lo,s5.2,s3.1],by linarith only [r2hi,s5.1,s3.2]⟩
  have oct : RoundsToThree sOct6 0.483 := by
    have a : 1.847759 < √(2+√2) ∧ √(2+√2) < 1.847760 :=
      sq_range_sqrt (by norm_num) (by norm_num) (by linarith only [r2lo]) (by linarith only [r2hi])
    have b : 0.765366 < √(2-√2) ∧ √(2-√2) < 0.765367 :=
      sq_range_sqrt (by norm_num) (by norm_num) (by linarith only [r2hi]) (by linarith only [r2lo])
    unfold sOct6
    constructor <;> linarith only [a.1,a.2,b.1,b.2,r2lo,r2hi]
  exact ⟨t1,t2,t3,t4,t5,t6,heptagon_rounding.1,heptagon_rounding.2.1,heptagon_rounding.2.2,
    nonagon_rounding,p0,pm,wt,oct⟩

set_option maxHeartbeats 800000 in
/-- The displayed square-triangle apex angle rounds to 36.87 degrees. -/
theorem square_triangle_angle_rounding :
    36.865 < arccos (4/5)*180/π ∧ arccos (4/5)*180/π < 36.875 := by
  let L (x : ℝ) := x-x^3/3+x^5/5-x^7/7
  let U (x : ℝ) := L x+x^9/9
  have dL (x : ℝ) : HasDerivAt L (1-x^2+x^4-x^6) x := by
    let i := hasDerivAt_id x
    convert (((i.sub ((i.pow 3).div_const 3)).add ((i.pow 5).div_const 5)).sub
      ((i.pow 7).div_const 7)) using 1 <;> first
      | (funext y; simp [L,id,Pi.add_apply,Pi.sub_apply,div_eq_mul_inv] <;> ring)
      | (norm_num <;> ring)
  have dU (x : ℝ) : HasDerivAt U (1-x^2+x^4-x^6+x^8) x := by
    convert (dL x).add (((hasDerivAt_id x).pow 9).div_const 9) using 1 <;> first
      | (funext y; simp [U,Pi.add_apply,div_eq_mul_inv] <;> ring)
      | (norm_num <;> ring)
  have dl (x : ℝ) := (hasDerivAt_arctan x).sub (dL x)
  have du (x : ℝ) := (dU x).sub (hasDerivAt_arctan x)
  have ml : Monotone (fun x => arctan x-L x) := by
    apply monotone_of_deriv_nonneg (fun x => (dl x).differentiableAt)
    intro x
    rw [(dl x).deriv,sub_nonneg,le_div_iff₀ (by positivity)]
    nlinarith only [pow_nonneg (sq_nonneg x) 4]
  have mu : Monotone (fun x => U x-arctan x) := by
    apply monotone_of_deriv_nonneg (fun x => (du x).differentiableAt)
    intro x
    rw [(du x).deriv,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [pow_nonneg (sq_nonneg x) 5]
  have lo := ml (show (0:ℝ) ≤ 1/3 by norm_num)
  have hi := mu (show (0:ℝ) ≤ 1/3 by norm_num)
  norm_num [L,U,arctan_zero] at lo hi
  have e : arccos (4/5) = 2*arctan (1/3) := by
    rw [arccos_eq_arctan (by norm_num),two_mul_arctan (by norm_num) (by norm_num)]
    congr 1
    rw [show 1-(4/5:ℝ)^2=(3/5)^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (3/5:ℝ))]
    norm_num
  rw [e,lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
  exact ⟨by linarith only [lo,pi_lt_d6],by linarith only [hi,pi_gt_d6]⟩

end NgonsOnCube
