import NgonsOnCube.Square

/-! The sharp square bound, without an external geometric hypothesis. -/
noncomputable section
open Real
namespace NgonsOnCube

lemma rectangle_dot_gt_one {a b c d : ℝ}
    (ha : 1 / 2 < a ∧ a ≤ 1) (hb : 1 / 2 < b ∧ b ≤ 1)
    (hc : 1 / 2 < c ∧ c ≤ 1) (hd : 1 / 2 < d ∧ d ≤ 1)
    (hA : 5 / 4 < a ^ 2 + c ^ 2) (hB : 5 / 4 < b ^ 2 + d ^ 2) :
    1 < a * b + c * d := by
  by_contra h
  have hp : a * b + c * d ≤ 1 := le_of_not_gt h
  have hp0 : 0 ≤ a * b + c * d :=
    add_nonneg (mul_nonneg (by linarith [ha.1]) (by linarith [hb.1]))
      (mul_nonneg (by linarith [hc.1]) (by linarith [hd.1]))
  have x : 0 ≤ 2 * a - c := by linarith [ha.1, hc.2]
  have y : 0 ≤ 2 * c - a := by linarith [hc.1, ha.2]
  have u : 0 ≤ 2 * b - d := by linarith [hb.1, hd.2]
  have v : 0 ≤ 2 * d - b := by linarith [hd.1, hb.2]
  have q1 : 4 * (a * d - b * c) ≤ 3 * (a * b + c * d) := by
    nlinarith [mul_nonneg x u, mul_nonneg y u, mul_nonneg y v]
  have q2 : -(3 * (a * b + c * d)) ≤ 4 * (a * d - b * c) := by
    nlinarith [mul_nonneg x u, mul_nonneg x v, mul_nonneg y v]
  have qlo : -(3 / 4 : ℝ) ≤ a * d - b * c := by linarith
  have qhi : a * d - b * c ≤ (3 / 4 : ℝ) := by linarith
  have qs : (a * d - b * c) ^ 2 ≤ 9 / 16 := by nlinarith
  have ps : (a * b + c * d) ^ 2 ≤ 1 := by nlinarith
  have hprod : (5 / 4 : ℝ) * (5 / 4) < (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) :=
    mul_lt_mul'' hA hB (by norm_num) (by norm_num)
  have e : (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) =
      (a * b + c * d) ^ 2 + (a * d - b * c) ^ 2 := by ring
  rw [e] at hprod
  linarith

lemma same_sign_abs_add {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  have hm : |x| * |y| = x * y := by rw [← abs_mul, abs_of_nonneg h]
  nlinarith [sq_abs x, sq_abs y, sq_abs (x + y), abs_nonneg x, abs_nonneg y,
    abs_nonneg (x + y)]

lemma three_have_same_sign (x y z : ℝ) : 0 ≤ x * y ∨ 0 ≤ x * z ∨ 0 ≤ y * z := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz <;>
    first
    | exact Or.inl (mul_nonneg hx hy)
    | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
    | exact Or.inr (Or.inl (mul_nonneg hx hz))
    | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
    | exact Or.inr (Or.inr (mul_nonneg hy hz))
    | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hy hz))

lemma large_norm_same_sign_impossible {a b c d e f : ℝ}
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hd : d ^ 2 ≤ 1) (he : e ^ 2 ≤ 1) (hf : f ^ 2 ≤ 1)
    (hA : 9 / 4 < a ^ 2 + c ^ 2 + e ^ 2)
    (hB : 9 / 4 < b ^ 2 + d ^ 2 + f ^ 2)
    (horth : a * b + c * d + e * f = 0)
    (hsign : 0 ≤ (a * b) * (c * d)) : False := by
  have ab : 1 / 2 < |a| ∧ |a| ≤ 1 := by
    constructor
    · nlinarith only [hA, hc, he, sq_abs a, abs_nonneg a]
    · nlinarith only [ha, sq_abs a, abs_nonneg a]
  have bb : 1 / 2 < |b| ∧ |b| ≤ 1 := by
    constructor
    · nlinarith only [hB, hd, hf, sq_abs b, abs_nonneg b]
    · nlinarith only [hb, sq_abs b, abs_nonneg b]
  have cb : 1 / 2 < |c| ∧ |c| ≤ 1 := by
    constructor
    · nlinarith only [hA, ha, he, sq_abs c, abs_nonneg c]
    · nlinarith only [hc, sq_abs c, abs_nonneg c]
  have db : 1 / 2 < |d| ∧ |d| ≤ 1 := by
    constructor
    · nlinarith only [hB, hb, hf, sq_abs d, abs_nonneg d]
    · nlinarith only [hd, sq_abs d, abs_nonneg d]
  have h := rectangle_dot_gt_one ab bb cb db
    (by nlinarith only [hA, he, sq_abs a, sq_abs c])
    (by nlinarith only [hB, hf, sq_abs b, sq_abs d])
  have ef : |e * f| ≤ 1 := by
    have eb : |e| ≤ 1 := by nlinarith only [he, sq_abs e, abs_nonneg e]
    have fb : |f| ≤ 1 := by nlinarith only [hf, sq_abs f, abs_nonneg f]
    rw [abs_mul]
    calc |e| * |f| ≤ 1 * |f| := mul_le_mul_of_nonneg_right eb (abs_nonneg f)
         _ ≤ 1 := by simpa using fb
  have eq : |a * b| + |c * d| = |e * f| := by
    rw [← same_sign_abs_add hsign, show a * b + c * d = -(e * f) by linarith, abs_neg]
  rw [abs_mul, abs_mul] at eq
  linarith

/-- Equal orthogonal vectors in [-1,1]^3 have squared norm at most 9/4. -/
lemma box_orthogonal_bound {a b c d e f L : ℝ}
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hd : d ^ 2 ≤ 1) (he : e ^ 2 ≤ 1) (hf : f ^ 2 ≤ 1)
    (hA : a ^ 2 + c ^ 2 + e ^ 2 = L) (hB : b ^ 2 + d ^ 2 + f ^ 2 = L)
    (horth : a * b + c * d + e * f = 0) : L ≤ 9 / 4 := by
  by_contra hn
  have hL : 9 / 4 < L := lt_of_not_ge hn
  rcases three_have_same_sign (a * b) (c * d) (e * f) with h | h | h
  · exact large_norm_same_sign_impossible ha hb hc hd he hf (by linarith) (by linarith) horth h
  · exact large_norm_same_sign_impossible ha hb he hf hc hd (by linarith) (by linarith)
      (by linarith) h
  · exact large_norm_same_sign_impossible hc hd he hf ha hb (by linarith) (by linarith)
      (by linarith) h

theorem square_bound {P : RegPoly 4} (hP : Inscribed P) : P.side ≤ 3 * √2 / 4 := by
  have hcoords : ∀ i : Fin 3, (2 * P.a i) ^ 2 ≤ 1 ∧ (2 * P.b i) ^ 2 ≤ 1 := by
    intro i
    obtain ⟨v0, v1, v2, v3⟩ := square_vertices (P := P) i
    have h0 := inCube_vertex hP 0 i
    have h1 := inCube_vertex hP 1 i
    have h2 := inCube_vertex hP 2 i
    have h3 := inCube_vertex hP 3 i
    rw [v0] at h0; rw [v1] at h1; rw [v2] at h2; rw [v3] at h3
    have a0 : -(1 / 2 : ℝ) ≤ P.a i := by linarith
    have a1 : P.a i ≤ 1 / 2 := by linarith
    have b0 : -(1 / 2 : ℝ) ≤ P.b i := by linarith
    have b1 : P.b i ≤ 1 / 2 := by linarith
    constructor <;> nlinarith
  have hA := P.a_sq; have hB := P.b_sq; have hAB := P.ab
  unfold dot at hA hB hAB
  have h := box_orthogonal_bound (L := 4 * P.R ^ 2)
    (hcoords 0).1 (hcoords 0).2 (hcoords 1).1 (hcoords 1).2 (hcoords 2).1 (hcoords 2).2
    (by nlinarith) (by nlinarith) (by nlinarith)
  have hR : P.R ≤ 3 / 4 := by nlinarith [P.R_pos]
  unfold RegPoly.side
  norm_num only [Nat.cast_ofNat]
  rw [sin_pi_div_four]
  nlinarith [Real.sqrt_nonneg 2]

theorem table4 : Claim.table4 := by
  ext s
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨side_pos (by norm_num) P, square_bound hP⟩
  · intro hs
    exact squareFamily hs

theorem largestSquare : Claim.largestSquare := by
  refine ⟨squareFamily ⟨by positivity, le_rfl⟩, ?_⟩
  rintro s ⟨P, hP, rfl⟩
  exact square_bound hP

end NgonsOnCube
