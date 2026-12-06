import NgonsOnCube.WidthFrame

/-!
# First-order descent by a small rotation

Paper lines 3270–3278: "Under an infinitesimal rotation with angular vector `v`, the function
`⟨eᵢ, uᵢ⟩` has derivative `v · (uᵢ × eᵢ)`." We make this exact with the Cayley rotation
`R_c x = x + 2/(1+|c|²) (c × x + c × (c × x))`, which is orthogonal (`cayley_dot`).

`descent`: suppose each coordinate `i` attains its decagon maximum only at the index `Kᵢ`
(mod 10), every value is at most `M`, and `k × q_{Kᵢ}` has negative `i`-th coordinate for
each `i`. Then rotating by `R_{t k}` for small `t > 0` gives a frame with `mval < M`.
No derivative is used: the estimates are explicit in `t`.
-/

noncomputable section

open Real Filter Topology

namespace NgonsOnCube
namespace Width

/-- Cross product on `Pt`. -/
def cross (a b : Pt) : Pt :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross_apply (a b : Pt) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := ⟨rfl, rfl, rfl⟩

lemma dot_self_nonneg (x : Pt) : 0 ≤ dot x x := by
  unfold dot; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- Cayley rotation with Gibbs vector `c`. -/
def cayley (c x : Pt) : Pt :=
  fun i => x i + 2 / (1 + dot c c) * (cross c x i + cross c (cross c x) i)

lemma cayley_dot (c x y : Pt) : dot (cayley c x) (cayley c y) = dot x y := by
  have hpos : 0 < 1 + dot c c := by linarith [dot_self_nonneg c]
  set a := 2 / (1 + dot c c) with ha_def
  have ha : a * (1 + dot c c) = 2 := by rw [ha_def]; field_simp
  unfold cayley
  rw [← ha_def]
  obtain ⟨x0, x1, x2⟩ := cross_apply c x
  obtain ⟨y0, y1, y2⟩ := cross_apply c y
  obtain ⟨u0, u1, u2⟩ := cross_apply c (cross c x)
  obtain ⟨v0, v1, v2⟩ := cross_apply c (cross c y)
  simp only [dot] at ha ⊢
  rw [x0, x1, x2, y0, y1, y2, u0, u1, u2, v0, v1, v2]
  rw [x0, x1, x2, y0, y1, y2]
  linear_combination (a * ((c 1 * x 2 - c 2 * x 1) * (c 1 * y 2 - c 2 * y 1)
    + (c 2 * x 0 - c 0 * x 2) * (c 2 * y 0 - c 0 * y 2)
    + (c 0 * x 1 - c 1 * x 0) * (c 0 * y 1 - c 1 * y 0))) * ha

lemma cayley_frame (c : Pt) {U V : Pt} (h : IsFrame U V) :
    IsFrame (cayley c U) (cayley c V) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [cayley_dot]; exact h1, by rw [cayley_dot]; exact h2, by rw [cayley_dot]; exact h3⟩

/-- The decagon vector `q_j` as a point. -/
def qv (U V : Pt) (j : ℤ) : Pt := fun l => dval U V l j

lemma qv_unit {U V : Pt} (h : IsFrame U V) (j : ℤ) : dot (qv U V j) (qv U V j) = 1 := by
  obtain ⟨hUU, hVV, hUV⟩ := h.sums
  have hcs := sin_sq_add_cos_sq ((j : ℝ) * π / 5)
  simp only [dot, qv, dval]
  set a := cos ((j : ℝ) * π / 5)
  set b := sin ((j : ℝ) * π / 5)
  linear_combination a ^ 2 * hUU + b ^ 2 * hVV + 2 * a * b * hUV + hcs

lemma dval_cayley (c U V : Pt) (i : Fin 3) (j : ℤ) :
    dval (cayley c U) (cayley c V) i j = dval U V i j
      + 2 / (1 + dot c c) * (cross c (qv U V j) i + cross c (cross c (qv U V j)) i) := by
  unfold dval cayley qv dval
  fin_cases i <;> simp [cross] <;> ring

lemma lagrange (a b : Pt) :
    dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma coord_abs_le {x : Pt} (h : dot x x ≤ 1) (i : Fin 3) : |x i| ≤ 1 := by
  simp only [dot] at h
  rw [abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
    sq_nonneg (x 2)]

lemma cross_small {k q : Pt} (hk : dot k k ≤ 1) (hq : dot q q = 1) :
    dot (cross k q) (cross k q) ≤ 1 ∧ dot (cross k (cross k q)) (cross k (cross k q)) ≤ 1 := by
  have h0 : 0 ≤ dot k k := dot_self_nonneg k
  have h1 : dot (cross k q) (cross k q) ≤ 1 := by
    rw [lagrange, hq]; nlinarith [sq_nonneg (dot k q)]
  refine ⟨h1, ?_⟩
  have h2 : 0 ≤ dot (cross k q) (cross k q) := dot_self_nonneg _
  rw [lagrange]; nlinarith [sq_nonneg (dot k (cross k q)), mul_le_mul hk h1 h2 zero_le_one]

lemma mval_lt_of_fin {U V : Pt} {M : ℝ} (h : ∀ i (j : Fin 10), dval U V i (j.val : ℤ) < M) :
    mval U V < M := by
  unfold mval
  rw [Finset.sup'_lt_iff]
  intro ij _
  exact h _ _

/-- **Descent.** A common first-order descent direction for the unique maximizers lowers the
largest decagon coordinate below `M`. -/
theorem descent {U V : Pt} (hF : IsFrame U V) (K : Fin 3 → ℤ) (M : ℝ) (k : Pt)
    (hk : dot k k ≤ 1) (hle : ∀ i, dval U V i (K i) ≤ M)
    (hlt : ∀ i (j : ℤ), j % 10 ≠ K i % 10 → dval U V i j < M)
    (hneg : ∀ i, cross k (qv U V (K i)) i < 0) :
    ∃ U' V' : Pt, IsFrame U' V' ∧ mval U' V' < M := by
  -- the rotated values
  have hval : ∀ (t : ℝ) (i : Fin 3) (j : ℤ),
      dval (cayley (t • k) U) (cayley (t • k) V) i j = dval U V i j
        + 2 / (1 + t ^ 2 * dot k k) * (t * cross k (qv U V j) i
          + t ^ 2 * cross k (cross k (qv U V j)) i) := by
    intro t i j
    rw [dval_cayley]
    have e1 : dot (t • k) (t • k) = t ^ 2 * dot k k := by simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : ∀ x : Pt, cross (t • k) x = t • cross k x := by
      intro x; funext l; fin_cases l <;> simp [cross] <;> ring
    rw [e1, e2, e2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have e3 : cross k (t • cross k (qv U V j)) = t • cross k (cross k (qv U V j)) := by
      funext l; fin_cases l <;> simp [cross] <;> ring
    rw [e3, Pi.smul_apply, smul_eq_mul]; ring
  have hk0 : 0 ≤ dot k k := dot_self_nonneg k
  have hbound : ∀ (i : Fin 3) (j : ℤ), |cross k (qv U V j) i| ≤ 1 ∧
      |cross k (cross k (qv U V j)) i| ≤ 1 := by
    intro i j
    obtain ⟨h1, h2⟩ := cross_small hk (qv_unit hF j)
    exact ⟨coord_abs_le h1 i, coord_abs_le h2 i⟩
  have hcoef : ∀ t : ℝ, 0 < 2 / (1 + t ^ 2 * dot k k) ∧ 2 / (1 + t ^ 2 * dot k k) ≤ 2 := by
    intro t
    have hp : 0 < 1 + t ^ 2 * dot k k := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hp]; nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hk0]
  have hev : ∀ ij : Fin 3 × Fin 10, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dval (cayley (t • k) U) (cayley (t • k) V) ij.1 (ij.2.val : ℤ) < M := by
    rintro ⟨i, j⟩
    by_cases hj : ((j.val : ℕ) : ℤ) % 10 = K i % 10
    · -- the maximizer: first-order decrease
      have hq : qv U V (j.val : ℤ) = qv U V (K i) := by
        funext l; exact dval_congr U V l hj
      have hd : dval U V i (j.val : ℤ) ≤ M := by rw [dval_congr U V i hj]; exact hle i
      set g := cross k (qv U V (K i)) i
      have hg := hneg i
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < -g by linarith)) ?_
      intro t ht
      obtain ⟨ht0, ht1⟩ := ht
      simp only [Set.mem_ofPred_eq]
      rw [hval, hq]
      obtain ⟨-, hb2⟩ := hbound i (K i)
      obtain ⟨hc1, -⟩ := hcoef t
      have hh : t * g + t ^ 2 * cross k (cross k (qv U V (K i))) i < 0 := by
        have := (abs_le.1 hb2).2
        nlinarith
      have := mul_neg_of_pos_of_neg hc1 hh
      linarith
    · have hd := hlt i (j.val : ℤ) hj
      set δ := M - dval U V i (j.val : ℤ)
      have hδ : 0 < δ := by simp only [δ]; linarith
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (δ / 8) by
        positivity)) ?_
      intro t ht
      obtain ⟨ht0, ht1⟩ := ht
      have ht2 : t < 1 := lt_of_lt_of_le ht1 (min_le_left _ _)
      have ht3 : t < δ / 8 := lt_of_lt_of_le ht1 (min_le_right _ _)
      simp only [Set.mem_ofPred_eq]
      rw [hval]
      obtain ⟨hb1, hb2⟩ := hbound i (j.val : ℤ)
      obtain ⟨hc1, hc2⟩ := hcoef t
      have hx : t * cross k (qv U V (j.val : ℤ)) i
          + t ^ 2 * cross k (cross k (qv U V (j.val : ℤ))) i ≤ 2 * t := by
        have := (abs_le.1 hb1).2; have := (abs_le.1 hb2).2
        nlinarith
      have hx' : 0 ≤ 2 * t := by linarith
      have : 2 / (1 + t ^ 2 * dot k k) * (t * cross k (qv U V (j.val : ℤ)) i
          + t ^ 2 * cross k (cross k (qv U V (j.val : ℤ))) i) ≤ 2 * (2 * t) := by
        calc _ ≤ 2 / (1 + t ^ 2 * dot k k) * (2 * t) := mul_le_mul_of_nonneg_left hx hc1.le
          _ ≤ 2 * (2 * t) := mul_le_mul_of_nonneg_right hc2 hx'
      linarith
  obtain ⟨t, ht, -⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨_, _, cayley_frame (t • k) hF, mval_lt_of_fin fun i j => ht (i, j)⟩

end Width
end NgonsOnCube
