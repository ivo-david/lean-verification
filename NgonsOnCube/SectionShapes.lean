import NgonsOnCube.Misc
import NgonsOnCube.OctagonClass

/-!
# Shapes of whole cube sections

General tools for identifying the complete cross-section of the cube by a plane.

* `extremePoints_planeSection`: when no coordinate of the normal vanishes, the extreme
  points of the section are exactly its points on the twelve cube edges.
* `extremePoints_eq_range`: the corresponding certificate for a listed set of corners.
* `wholeSection_eq_planeSection`: the plane spanned by a regular polygon is the plane
  `dot u p = dot u c` for any nonzero `u` orthogonal to the polygon frame.
-/

noncomputable section

open Real Set

namespace NgonsOnCube

/-! ### Extreme points of a plane section -/

/-- A point of the cube lies on a cube edge: two coordinates are at a wall level. -/
def OnEdge (p : Pt) : Prop :=
  (Lv (p 0) ∧ Lv (p 1)) ∨ (Lv (p 0) ∧ Lv (p 2)) ∨ (Lv (p 1) ∧ Lv (p 2))

private lemma wall_fixed_of_openSegment {x y z : Pt} (hx : InCube x) (hy : InCube y)
    (hz : z ∈ openSegment ℝ x y) (k : Fin 3) (hk : Lv (z k)) : x k = z k := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hxk := hx k; have hyk := hy k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  rcases hk with h | h
  · have h1 : a * x k = 0 := by nlinarith [mul_nonneg ha.le hxk.1, mul_nonneg hb.le hyk.1]
    have h2 : x k = 0 := (mul_eq_zero.mp h1).resolve_left ha.ne'
    rw [h, h2]
  · have h1 : a * (1 - x k) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxk.2), mul_nonneg hb.le (sub_nonneg.mpr hyk.2)]
    have h2 : x k = 1 := by
      have := (mul_eq_zero.mp h1).resolve_left ha.ne'; linarith
    rw [h, h2]

/-- A section point on a cube edge is an extreme point when no normal coordinate vanishes. -/
lemma extreme_of_edge {u p : Pt} {h : ℝ} (hu : ∀ i, u i ≠ 0) (hp : p ∈ planeSection u h)
    (i j : Fin 3) (hij : i ≠ j) (hi : Lv (p i)) (hj : Lv (p j)) :
    p ∈ (planeSection u h).extremePoints ℝ := by
  refine ⟨hp, ?_⟩
  intro x hx y hy hseg
  have ei := wall_fixed_of_openSegment hx.1 hy.1 hseg i hi
  have ej := wall_fixed_of_openSegment hx.1 hy.1 hseg j hj
  have eq : dot u x = dot u p := hx.2.trans hp.2.symm
  funext k
  by_cases hki : k = i
  · rw [hki]; exact ei
  by_cases hkj : k = j
  · rw [hkj]; exact ej
  apply mul_left_cancel₀ (hu k)
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first | contradiction | (simp only [dot, ei, ej] at eq; linarith only [eq])

/-- **Extreme points of a section.** If no coordinate of the normal vanishes, the extreme
points of the whole section are exactly its points on cube edges. -/
theorem extremePoints_planeSection {u : Pt} {h : ℝ} (hu : ∀ i, u i ≠ 0) :
    (planeSection u h).extremePoints ℝ = {p | p ∈ planeSection u h ∧ OnEdge p} := by
  ext p; constructor
  · intro e
    refine ⟨e.1, ?_⟩
    obtain ⟨i, j, hij, hi, hj⟩ := planeSection_extreme_two_walls e
    unfold OnEdge
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | contradiction | tauto
  · rintro ⟨hp, he⟩
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact extreme_of_edge hu hp 0 1 (by decide) a b
    · exact extreme_of_edge hu hp 0 2 (by decide) a b
    · exact extreme_of_edge hu hp 1 2 (by decide) a b

/-- A certificate for the corners of a section: every listed corner is a section point on
a cube edge, and every section point on a cube edge is listed. -/
theorem extremePoints_eq_range {u : Pt} {h : ℝ} (hu : ∀ i, u i ≠ 0) {m : ℕ} (f : Fin m → Pt)
    (hf : ∀ k, InCube (f k) ∧ dot u (f k) = h ∧ OnEdge (f k))
    (hcov : ∀ p : Pt, InCube p → dot u p = h → OnEdge p → ∃ k, f k = p) :
    (planeSection u h).extremePoints ℝ = Set.range f := by
  rw [extremePoints_planeSection hu]
  ext p; constructor
  · rintro ⟨⟨hc, hs⟩, he⟩; exact hcov p hc hs he
  · rintro ⟨k, rfl⟩; exact ⟨⟨(hf k).1, (hf k).2.1⟩, (hf k).2.2⟩

/-- Number of corners. -/
lemma ncard_extreme_of_range {S : Set Pt} {m : ℕ} {f : Fin m → Pt} (hS : S = Set.range f)
    (hf : Function.Injective f) : S.ncard = m := by
  rw [hS, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma vec3_eq {a b c a' b' c' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    (![a, b, c] : Pt) = ![a', b', c'] := by subst h0 h1 h2; rfl

lemma pt_eta (p : Pt) : p = ![p 0, p 1, p 2] := by
  funext i; fin_cases i <;> rfl

lemma onEdge_vec {a b c : ℝ} :
    OnEdge ![a, b, c] ↔ (Lv a ∧ Lv b) ∨ (Lv a ∧ Lv c) ∨ (Lv b ∧ Lv c) := Iff.rfl

lemma inCube_vec {a b c : ℝ} :
    InCube ![a, b, c] ↔ (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

lemma dot_vec {u0 u1 u2 a b c : ℝ} :
    dot ![u0, u1, u2] ![a, b, c] = u0 * a + u1 * b + u2 * c := rfl

/-! ### The plane of a polygon -/

/-- The cross product. -/
def cross (a b : Pt) : Pt := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma perp_cross {a b q : Pt} (ha : dot q a = 0) (hb : dot q b = 0) (i : Fin 3) :
    q i * dot (cross a b) (cross a b) = cross a b i * dot (cross a b) q := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at ha hb ⊢
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · linear_combination ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb
      - ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
  · linear_combination ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb
      - ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
  · linear_combination ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb
      - ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha

/-- **The plane of a polygon.** For any nonzero `u` orthogonal to the frame of `P`, the
whole section in the plane of `P` is the section `dot u p = dot u P.c`. -/
theorem wholeSection_eq_planeSection {n : ℕ} (P : RegPoly n) {u : Pt} (hu : u ≠ 0)
    (ha : dot u P.a = 0) (hb : dot u P.b = 0) :
    P.wholeSection = planeSection u (dot u P.c) := by
  ext p; constructor
  · rintro ⟨hc, x, y, rfl⟩
    refine ⟨hc, ?_⟩
    simp only [RegPoly.planePoint, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    linear_combination x * ha + y * hb
  · rintro ⟨hc, hs⟩
    have hR := P.R_pos
    have R2 : 0 < P.R ^ 2 := by positivity
    set x := dot (p - P.c) P.a / P.R ^ 2 with hx
    set y := dot (p - P.c) P.b / P.R ^ 2 with hy
    refine ⟨hc, x, y, ?_⟩
    let N := cross P.a P.b
    have hN : dot N N = P.R ^ 4 := by
      have e : dot N N = dot P.a P.a * dot P.b P.b - dot P.a P.b ^ 2 := by
        simp only [N, dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      rw [e, P.a_sq, P.b_sq, P.ab]; ring
    let v : Pt := p - P.planePoint x y
    have xa : x * P.R ^ 2 = dot (p - P.c) P.a := by rw [hx]; field_simp
    have yb : y * P.R ^ 2 = dot (p - P.c) P.b := by rw [hy]; field_simp
    have aa := P.a_sq; have bb := P.b_sq; have ab := P.ab
    simp only [dot, Pi.sub_apply] at xa yb aa bb ab
    have va : dot v P.a = 0 := by
      simp only [v, dot, RegPoly.planePoint, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -xa - x * aa - y * ab
    have vb : dot v P.b = 0 := by
      simp only [v, dot, RegPoly.planePoint, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -yb - x * ab - y * bb
    have vu : dot v u = 0 := by
      have ha' := ha; have hb' := hb
      simp only [v, dot, RegPoly.planePoint, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hs ha' hb' ⊢
      linear_combination hs - x * ha' - y * hb'
    have Pv := perp_cross va vb
    have Pu := perp_cross ha hb
    rw [hN] at Pv Pu
    have R4 : 0 < P.R ^ 4 := by positivity
    have Nu : dot N u ≠ 0 := by
      intro h0
      apply hu
      funext i
      have h1 := Pu i
      change u i * P.R ^ 4 = N i * dot N u at h1
      rw [h0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right R4.ne'
    have Nv : dot N v = 0 := by
      have key : dot v u * (P.R ^ 4) ^ 2 = dot N v * dot N u * P.R ^ 4 := by
        have p0 := Pv 0; have p1 := Pv 1; have p2 := Pv 2
        have q0 := Pu 0; have q1 := Pu 1; have q2 := Pu 2
        change v 0 * P.R ^ 4 = N 0 * dot N v at p0
        change v 1 * P.R ^ 4 = N 1 * dot N v at p1
        change v 2 * P.R ^ 4 = N 2 * dot N v at p2
        change u 0 * P.R ^ 4 = N 0 * dot N u at q0
        change u 1 * P.R ^ 4 = N 1 * dot N u at q1
        change u 2 * P.R ^ 4 = N 2 * dot N u at q2
        have e : dot N v * dot N u * (N 0 * N 0 + N 1 * N 1 + N 2 * N 2) =
            dot N v * dot N u * P.R ^ 4 := by rw [← hN]; rfl
        rw [show dot v u = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 from rfl]
        linear_combination (u 0 * P.R ^ 4) * p0 + (N 0 * dot N v) * q0 +
          (u 1 * P.R ^ 4) * p1 + (N 1 * dot N v) * q1 +
          (u 2 * P.R ^ 4) * p2 + (N 2 * dot N v) * q2 + e
      rw [vu, zero_mul] at key
      have := mul_eq_zero.mp key.symm
      rcases this with h1 | h1
      · exact (mul_eq_zero.mp h1).resolve_right Nu
      · exact absurd h1 R4.ne'
    funext i
    have h1 := Pv i
    change v i * P.R ^ 4 = N i * dot N v at h1
    rw [Nv, mul_zero] at h1
    have h2 : v i = 0 := (mul_eq_zero.mp h1).resolve_right R4.ne'
    simp only [v, Pi.sub_apply] at h2
    linarith

/-- A plane containing every vertex of a regular polygon is the plane of its frame. -/
theorem plane_of_vertices {n : ℕ} (hn : 3 ≤ n) (P : RegPoly n) {u : Pt} {h : ℝ}
    (hv : ∀ j : ℤ, dot u (P.vertex j) = h) :
    dot u P.a = 0 ∧ dot u P.b = 0 ∧ dot u P.c = h := by
  have expand : ∀ j : ℤ, dot u (P.vertex j) = dot u P.c +
      cos (RegPoly.angle n j) * dot u P.a + sin (RegPoly.angle n j) * dot u P.b := by
    intro j
    simp only [dot, RegPoly.vertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let α := 2 * π / (n : ℝ)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < α ∧ α < π := by
    constructor
    · dsimp [α]; positivity
    · dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hc : cos α < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by norm_num) hα.2.le hα.1
  have e0 := expand 0; have e1 := expand 1; have e2 := expand (-1)
  rw [hv] at e0 e1 e2
  have a0 : RegPoly.angle n 0 = 0 := by simp [RegPoly.angle]
  have a1 : RegPoly.angle n 1 = α := by simp [RegPoly.angle, α]
  have a2 : RegPoly.angle n (-1) = -α := by simp [RegPoly.angle, α, neg_div]
  rw [a0, cos_zero, sin_zero] at e0
  rw [a1] at e1
  rw [a2, cos_neg, sin_neg] at e2
  have hb : dot u P.b = 0 :=
    (mul_eq_zero.mp (show sin α * dot u P.b = 0 by linarith)).resolve_left hs.ne'
  have ha : dot u P.a = 0 := by
    rw [hb] at e1
    exact (mul_eq_zero.mp (show (cos α - 1) * dot u P.a = 0 by linarith)).resolve_left
      (by linarith)
  exact ⟨ha, hb, by rw [ha] at e0; linarith⟩

/-- The whole section of a polygon whose vertices all lie on the plane `dot u p = h`. -/
theorem wholeSection_of_vertices {n : ℕ} (hn : 3 ≤ n) (P : RegPoly n) {u : Pt} {h : ℝ}
    (hu : u ≠ 0) (hv : ∀ j : ℤ, dot u (P.vertex j) = h) :
    P.wholeSection = planeSection u h := by
  obtain ⟨ha, hb, hc⟩ := plane_of_vertices hn P hv
  rw [wholeSection_eq_planeSection P hu ha hb, hc]

/-- Tactic: identify an edge point with one of up to six listed corners, or refute it. -/
syntax "corner_tac" : tactic
macro_rules
  | `(tactic| corner_tac) => `(tactic| first
      | (exfalso; linarith)
      | (refine ⟨0, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith))
      | (refine ⟨1, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith))
      | (refine ⟨2, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith))
      | (refine ⟨3, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith))
      | (refine ⟨4, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith))
      | (refine ⟨5, ?_⟩; funext l; fin_cases l <;> (try simp) <;>
          first | done | linarith | (field_simp; linarith)))

/-- Tactic: injectivity of an explicit list of corners. -/
syntax "corner_inj" : tactic
macro_rules
  | `(tactic| corner_inj) => `(tactic| (
      intro i j e
      have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at e0 e1 e2 <;>
        first | linarith | (field_simp at e0 e1 e2; linarith))))

/-- Tactic: the listed corners lie in the cube, on the plane and on cube edges. -/
syntax "corner_mem" : tactic
macro_rules
  | `(tactic| corner_mem) => `(tactic| (
      intro i
      fin_cases i <;> refine ⟨inCube_vec.2 ?_, ?_, ?_⟩ <;>
        simp [dot_vec, OnEdge, Lv] <;> (try refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩) <;>
        (try constructor) <;>
        first | assumption | linarith | (field_simp; linarith) | field_simp | ring))

/-! ### Sections by `x + y + k z = h` -/

/-- Corners of `x+y+kz=h` when `0 < h-k` and `h < 1`: a quadrilateral. -/
@[simp] def quad11k (k h : ℝ) : Fin 4 → Pt :=
  ![![h, 0, 0], ![0, h, 0], ![0, h - k, 1], ![h - k, 0, 1]]

/-- Corners of `x+y+kz=h` when `1 < h < 2` and `h < k`: a pentagon. -/
@[simp] def pent11k (k h : ℝ) : Fin 5 → Pt :=
  ![![0, 0, h / k], ![1, 0, (h - 1) / k], ![1, h - 1, 0], ![h - 1, 1, 0], ![0, 1, (h - 1) / k]]

/-- Corners of `x+y+kz=h` when `1 < h < 2` and `0 < h-k < 1`: a hexagon. -/
@[simp] def hex11k (k h : ℝ) : Fin 6 → Pt :=
  ![![h - k, 0, 1], ![1, 0, (h - 1) / k], ![1, h - 1, 0], ![h - 1, 1, 0], ![0, 1, (h - 1) / k],
    ![0, h - k, 1]]

private lemma u11k_ne {k : ℝ} (hk : 0 < k) : ∀ i, (![1, 1, k] : Pt) i ≠ 0 := by
  intro i; fin_cases i <;> simp [hk.ne']

theorem section_11k_quad {k h : ℝ} (hk : 0 < k) (h0 : k < h) (h1 : h < 1) :
    (planeSection ![1, 1, k] h).extremePoints ℝ = Set.range (quad11k k h) ∧
      Function.Injective (quad11k k h) := by
  refine ⟨extremePoints_eq_range (u11k_ne hk) _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have k0 : 0 ≤ k * c := mul_nonneg hk.le c0
  have k1 : k * c ≤ k := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

theorem section_11k_pent {k h : ℝ} (h1 : 1 < h) (h2 : h < 2) (hk : h < k) :
    (planeSection ![1, 1, k] h).extremePoints ℝ = Set.range (pent11k k h) ∧
      Function.Injective (pent11k k h) := by
  have k0' : 0 < k := by linarith
  have q0 : 0 < (h - 1) / k := div_pos (by linarith) k0'
  have q1 : (h - 1) / k < 1 := (div_lt_one k0').mpr (by linarith)
  have r0 : 0 < h / k := div_pos (by linarith) k0'
  have r1 : h / k < 1 := (div_lt_one k0').mpr hk
  have qr : (h - 1) / k < h / k := div_lt_div_of_pos_right (by linarith) k0'
  have kne : k ≠ 0 := k0'.ne'
  refine ⟨extremePoints_eq_range (u11k_ne k0') _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have k0 : 0 ≤ k * c := mul_nonneg k0'.le c0
  have k1 : k * c ≤ k := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

theorem section_11k_hex {k h : ℝ} (h1 : 1 < h) (h2 : h < 2) (hk : k < h) (hk1 : h - k < 1) :
    (planeSection ![1, 1, k] h).extremePoints ℝ = Set.range (hex11k k h) ∧
      Function.Injective (hex11k k h) := by
  have k0' : 0 < k := by linarith
  have q0 : 0 < (h - 1) / k := div_pos (by linarith) k0'
  have q1 : (h - 1) / k < 1 := (div_lt_one k0').mpr (by linarith)
  refine ⟨extremePoints_eq_range (u11k_ne k0') _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have k0 : 0 ≤ k * c := mul_nonneg k0'.le c0
  have k1 : k * c ≤ k := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

/-! ### Sections by `g x + y + g z = e` (the case II heptagon) -/

/-- Corners of `g(x+z)+y=e` when `g < e < 2g` and `e < 1`: a pentagon. -/
@[simp] def pentG (g e : ℝ) : Fin 5 → Pt :=
  ![![1, 0, e / g - 1], ![e / g - 1, 0, 1], ![0, e - g, 1], ![0, e, 0], ![1, e - g, 0]]

theorem section_g1g_pent {g e : ℝ} (hg : 0 < g) (h0 : g < e) (h1 : e < 2 * g) (h2 : e < 1) :
    (planeSection ![g, 1, g] e).extremePoints ℝ = Set.range (pentG g e) ∧
      Function.Injective (pentG g e) := by
  have hu : ∀ i, (![g, 1, g] : Pt) i ≠ 0 := by intro i; fin_cases i <;> simp [hg.ne']
  have q0 : 0 < e / g - 1 := by rw [sub_pos, one_lt_div hg]; exact h0
  have q1 : e / g - 1 < 1 := by rw [sub_lt_iff_lt_add, div_lt_iff₀ hg]; linarith
  have qm : g * (e / g - 1) = e - g := by field_simp
  refine ⟨extremePoints_eq_range hu _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have ga0 : 0 ≤ g * a := mul_nonneg hg.le a0
  have ga1 : g * a ≤ g := by nlinarith
  have gc0 : 0 ≤ g * c := mul_nonneg hg.le c0
  have gc1 : g * c ≤ g := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

/-! ### Sections by `x - y + m z = e` (the case III heptagon) -/

/-- Corners of `x-y+mz=e` when `0 < e < m < 1`: a hexagon with a corner on every face. -/
@[simp] def hexM (m e : ℝ) : Fin 6 → Pt :=
  ![![e, 0, 0], ![1, 1 - e, 0], ![1, 1, e / m], ![e + 1 - m, 1, 1], ![0, m - e, 1], ![0, 0, e / m]]

theorem section_1m_hex {m e : ℝ} (h0 : 0 < e) (h1 : e < m) (h2 : m < 1) :
    (planeSection ![1, -1, m] e).extremePoints ℝ = Set.range (hexM m e) ∧
      Function.Injective (hexM m e) := by
  have hm : 0 < m := by linarith
  have hu : ∀ i, (![1, -1, m] : Pt) i ≠ 0 := by intro i; fin_cases i <;> simp [hm.ne']
  have q0 : 0 < e / m := div_pos h0 hm
  have q1 : e / m < 1 := (div_lt_one hm).mpr h1
  have qm : m * (e / m) = e := by field_simp
  refine ⟨extremePoints_eq_range hu _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have mc0 : 0 ≤ m * c := mul_nonneg hm.le c0
  have mc1 : m * c ≤ m := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

/-! ### Sections by `2x + y - 2z = s - 2` (the parallel square family) -/

@[simp] def triS (s : ℝ) : Fin 3 → Pt := ![![s / 2, 0, 1], ![0, s, 1], ![0, 0, 1 - s / 2]]
@[simp] def quadS (s : ℝ) : Fin 4 → Pt :=
  ![![0, 0, 1 - s / 2], ![s / 2, 0, 1], ![(s - 1) / 2, 1, 1], ![0, 1, (3 - s) / 2]]
@[simp] def hexS (s : ℝ) : Fin 6 → Pt :=
  ![![(s - 2) / 2, 0, 0], ![1, 0, (4 - s) / 2], ![1, s - 2, 1], ![(s - 1) / 2, 1, 1],
    ![0, 1, (3 - s) / 2], ![0, s - 2, 0]]

private lemma uS_ne : ∀ i, (![2, 1, -2] : Pt) i ≠ 0 := by intro i; fin_cases i <;> norm_num

theorem section_square_tri {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    (planeSection ![2, 1, -2] (s - 2)).extremePoints ℝ = Set.range (triS s) ∧
      Function.Injective (triS s) := by
  refine ⟨extremePoints_eq_range uS_ne _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

theorem section_square_quad {s : ℝ} (h0 : 1 < s) (h1 : s ≤ 2) :
    (planeSection ![2, 1, -2] (s - 2)).extremePoints ℝ = Set.range (quadS s) ∧
      Function.Injective (quadS s) := by
  refine ⟨extremePoints_eq_range uS_ne _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

theorem section_square_hex {s : ℝ} (h0 : 2 < s) (h1 : s < 3) :
    (planeSection ![2, 1, -2] (s - 2)).extremePoints ℝ = Set.range (hexS s) ∧
      Function.Injective (hexS s) := by
  refine ⟨extremePoints_eq_range uS_ne _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

/-! ### Sections by `q x + y + z = e` (the parallel pentagon family) -/

@[simp] def triP (q e : ℝ) : Fin 3 → Pt := ![![e / q, 0, 0], ![0, e, 0], ![0, 0, e]]
@[simp] def trapP (q e : ℝ) : Fin 4 → Pt :=
  ![![1, e - q, 0], ![1, 0, e - q], ![0, 0, e], ![0, e, 0]]

theorem section_pent_tri {q e : ℝ} (hq1 : q < 1) (h0 : 0 < e) (h1 : e ≤ q) :
    (planeSection ![q, 1, 1] e).extremePoints ℝ = Set.range (triP q e) ∧
      Function.Injective (triP q e) := by
  have hq : 0 < q := by linarith
  have hu : ∀ i, (![q, 1, 1] : Pt) i ≠ 0 := by intro i; fin_cases i <;> simp [hq.ne']
  have r0 : 0 < e / q := div_pos h0 hq
  have r1 : e / q ≤ 1 := (div_le_one hq).mpr h1
  have rm : q * (e / q) = e := by field_simp
  refine ⟨extremePoints_eq_range hu _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have qa0 : 0 ≤ q * a := mul_nonneg hq.le a0
  have qa1 : q * a ≤ q := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

theorem section_pent_trap {q e : ℝ} (hq : 0 < q) (h0 : q < e) (h1 : e < 1) :
    (planeSection ![q, 1, 1] e).extremePoints ℝ = Set.range (trapP q e) ∧
      Function.Injective (trapP q e) := by
  have hu : ∀ i, (![q, 1, 1] : Pt) i ≠ 0 := by intro i; fin_cases i <;> simp [hq.ne']
  refine ⟨extremePoints_eq_range hu _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  have qa0 : 0 ≤ q * a := mul_nonneg hq.le a0
  have qa1 : q * a ≤ q := by nlinarith
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

/-! ### The section `x - y + 2z = 1` through a main diagonal -/

@[simp] def rhombusV : Fin 4 → Pt := ![![1, 0, 0], ![1, 1, 1 / 2], ![0, 1, 1], ![0, 0, 1 / 2]]

theorem section_rhombus :
    (planeSection ![1, -1, 2] 1).extremePoints ℝ = Set.range rhombusV ∧
      Function.Injective rhombusV := by
  have hu : ∀ i, (![1, -1, 2] : Pt) i ≠ 0 := by intro i; fin_cases i <;> norm_num
  refine ⟨extremePoints_eq_range hu _ (by corner_mem) ?_, by corner_inj⟩
  intro p hc hs he
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = ![a, b, c] := ⟨_, _, _, pt_eta p⟩
  rw [inCube_vec] at hc; rw [dot_vec] at hs; rw [onEdge_vec] at he
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hc
  rcases he with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;>
    subst ha hb <;> corner_tac

end NgonsOnCube
