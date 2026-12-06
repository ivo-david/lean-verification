import NgonsOnCube.WidthAngles
import NgonsOnCube.WidthDescent

/-!
# Stationarity and the matrix `M`

Paper lines 3270–3302. Let `uᵢ = q_{Kᵢ}` be the maximizing decagon vectors and
`gᵢ = uᵢ × eᵢ`. If `det (g₀, g₁, g₂) ≠ 0`, some rotation decreases all three maxima
(`WidthDescent.lean`). If the determinant vanishes, the Cramer identity
`∑ (n · (g_{i+1} × g_{i+2})) gᵢ = det(g) n` gives the stationarity relation
`∑ μᵢ gᵢ = 0` with `μᵢ = n_{i+1} n_{i+2} sin ((K_{i+2} − K_{i+1}) π/5)`.

Taking components along `U`, `V` and `n` yields the two in-plane equations and the normal
equation, which are exactly `S pᵢ = λᵢ aᵢ` for the `2 × 2` matrix
`S = ∑ λⱼ aⱼ pⱼᵀ` and its symmetry (`S_rows`). `pattern_apply` feeds these into
`compare_pattern` for any labelling of the three maximizers.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

/-- Standard basis vector `eᵢ`. -/
def ebasis (i : Fin 3) : Pt := fun l => if l = i then 1 else 0

lemma dot_cross_ebasis (k q : Pt) (i : Fin 3) : dot k (cross q (ebasis i)) = cross k q i := by
  fin_cases i <;> simp [dot, cross, ebasis] <;> ring

lemma cramer_dot (g0 g1 g2 : Pt) :
    dot (cross g1 g2 + cross g2 g0 + cross g0 g1) g0 = dot g0 (cross g1 g2) ∧
    dot (cross g1 g2 + cross g2 g0 + cross g0 g1) g1 = dot g0 (cross g1 g2) ∧
    dot (cross g1 g2 + cross g2 g0 + cross g0 g1) g2 = dot g0 (cross g1 g2) := by
  simp only [dot, cross, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by ring⟩

lemma cramer_cyc (x g0 g1 g2 : Pt) (l : Fin 3) :
    dot x (cross g1 g2) * g0 l + dot x (cross g2 g0) * g1 l + dot x (cross g0 g1) * g2 l
      = dot g0 (cross g1 g2) * x l := by
  fin_cases l <;> simp [dot, cross] <;> ring

lemma mu_id (U V : Pt) (a1 b1 a2 b2 : ℝ) (i1 i2 : Fin 3) :
    dot (nrm U V) (cross (cross (fun l => a1 * U l + b1 * V l) (ebasis i1))
      (cross (fun l => a2 * U l + b2 * V l) (ebasis i2)))
      = nrm U V i1 * nrm U V i2 * (a1 * b2 - b1 * a2) := by
  fin_cases i1 <;> fin_cases i2 <;> simp [dot, cross, nrm, ebasis] <;> ring

lemma dotU_g (U V : Pt) (a b : ℝ) (i : Fin 3) :
    dot U (cross (fun l => a * U l + b * V l) (ebasis i)) = b * nrm U V i := by
  fin_cases i <;> simp [dot, cross, nrm, ebasis] <;> ring

lemma dotV_g (U V : Pt) (a b : ℝ) (i : Fin 3) :
    dot V (cross (fun l => a * U l + b * V l) (ebasis i)) = -a * nrm U V i := by
  fin_cases i <;> simp [dot, cross, nrm, ebasis] <;> ring

lemma dotn_g {U V : Pt} (hF : IsFrame U V) (a b : ℝ) (i : Fin 3) :
    dot (nrm U V) (cross (fun l => a * U l + b * V l) (ebasis i)) = a * V i - b * U i := by
  obtain ⟨hUU, hVV, hUV⟩ := hF.sums
  fin_cases i <;> simp [dot, cross, nrm, ebasis]
  · linear_combination (V 0 * a) * hUU + (-U 0 * b) * hVV + (-U 0 * a + V 0 * b) * hUV
  · linear_combination (V 1 * a) * hUU + (-U 1 * b) * hVV + (-U 1 * a + V 1 * b) * hUV
  · linear_combination (V 2 * a) * hUU + (-U 2 * b) * hVV + (-U 2 * a + V 2 * b) * hUV

lemma qv_eq (U V : Pt) (K : ℤ) :
    qv U V K = fun l => cos (K * π / 5) * U l + sin (K * π / 5) * V l := rfl

/-- The rows of `S = ∑ λⱼ aⱼ pⱼᵀ` (paper line 3290, `M pᵢ = λᵢ uᵢ`). -/
theorem S_rows {U V : Pt} (hF : IsFrame U V) (lam ax ay : Fin 3 → ℝ)
    (h1 : lam 0 * ay 0 * nrm U V 0 + lam 1 * ay 1 * nrm U V 1 + lam 2 * ay 2 * nrm U V 2 = 0)
    (h2 : lam 0 * ax 0 * nrm U V 0 + lam 1 * ax 1 * nrm U V 1 + lam 2 * ax 2 * nrm U V 2 = 0)
    (h3 : lam 0 * (ax 0 * V 0 - ay 0 * U 0) + lam 1 * (ax 1 * V 1 - ay 1 * U 1)
      + lam 2 * (ax 2 * V 2 - ay 2 * U 2) = 0) (i : Fin 3) :
    (lam 0 * ax 0 * U 0 + lam 1 * ax 1 * U 1 + lam 2 * ax 2 * U 2) * U i
      + (lam 0 * ax 0 * V 0 + lam 1 * ax 1 * V 1 + lam 2 * ax 2 * V 2) * V i = lam i * ax i ∧
    (lam 0 * ax 0 * V 0 + lam 1 * ax 1 * V 1 + lam 2 * ax 2 * V 2) * U i
      + (lam 0 * ay 0 * V 0 + lam 1 * ay 1 * V 1 + lam 2 * ay 2 * V 2) * V i = lam i * ay i := by
  have r := row_rel hF
  have r0i := r 0 i; have r1i := r 1 i; have r2i := r 2 i
  set n := nrm U V
  fin_cases i <;> simp at r0i r1i r2i ⊢
  · constructor
    · linear_combination (lam 0 * ax 0) * r0i + (lam 1 * ax 1) * r1i + (lam 2 * ax 2) * r2i
        - n 0 * h2
    · linear_combination (lam 0 * ay 0) * r0i + (lam 1 * ay 1) * r1i + (lam 2 * ay 2) * r2i
        - n 0 * h1 + U 0 * h3
  · constructor
    · linear_combination (lam 0 * ax 0) * r0i + (lam 1 * ax 1) * r1i + (lam 2 * ax 2) * r2i
        - n 1 * h2
    · linear_combination (lam 0 * ay 0) * r0i + (lam 1 * ay 1) * r1i + (lam 2 * ay 2) * r2i
        - n 1 * h1 + U 1 * h3
  · constructor
    · linear_combination (lam 0 * ax 0) * r0i + (lam 1 * ax 1) * r1i + (lam 2 * ax 2) * r2i
        - n 2 * h2
    · linear_combination (lam 0 * ay 0) * r0i + (lam 1 * ay 1) * r1i + (lam 2 * ay 2) * r2i
        - n 2 * h1 + U 2 * h3

lemma psd_of_tr_det {s11 s12 s22 : ℝ} (htr : 0 < s11 + s22) (hdet : 0 < s11 * s22 - s12 ^ 2) :
    0 ≤ s11 ∧ 0 ≤ s22 ∧ s12 ^ 2 ≤ s11 * s22 := by
  have hp : 0 < s11 * s22 := by nlinarith [sq_nonneg s12]
  refine ⟨?_, ?_, by linarith⟩
  · by_contra h; push Not at h
    have : s22 < 0 := by
      by_contra h'; push Not at h'; nlinarith
    linarith
  · by_contra h; push Not at h
    have : s11 < 0 := by
      by_contra h'; push Not at h'; nlinarith
    linarith

lemma perm_sum (w : Fin 3 → ℝ) {f mm l : Fin 3} (hfm : f ≠ mm) (hfl : f ≠ l) (hml : mm ≠ l) :
    w f + w mm + w l = w 0 + w 1 + w 2 := by
  fin_cases f <;> fin_cases mm <;> fin_cases l <;> simp at hfm hfl hml ⊢ <;> ring

/-- Apply `compare_pattern` when the maximizers are `a_f`, `a_mm`, `a_l` with
`K_f ≡ K_mm − 3` and `K_l ≡ K_mm + 3` (mod 10). -/
theorem pattern_apply (U V ax ay lam : Fin 3 → ℝ) (s11 s12 s22 M : ℝ) (f mm l : Fin 3)
    (hfm : f ≠ mm) (hfl : f ≠ l) (hml : mm ≠ l)
    (hUU : U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 = 1) (hVV : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 = 1)
    (hUV : U 0 * V 0 + U 1 * V 1 + U 2 * V 2 = 0)
    (he : ax mm ^ 2 + ay mm ^ 2 = 1)
    (hf : ax f = -sin (π / 10) * ax mm + cos (π / 10) * ay mm ∧
      ay f = -sin (π / 10) * ay mm - cos (π / 10) * ax mm)
    (hl' : ax l = -sin (π / 10) * ax mm - cos (π / 10) * ay mm ∧
      ay l = -sin (π / 10) * ay mm + cos (π / 10) * ax mm)
    (h11 : 0 ≤ s11) (h22 : 0 ≤ s22) (hd : s12 ^ 2 ≤ s11 * s22)
    (hlam : ∀ i, 0 ≤ lam i) (hlpos : 0 < lam 0 + lam 1 + lam 2)
    (hSx : ∀ i, s11 * U i + s12 * V i = lam i * ax i)
    (hSy : ∀ i, s12 * U i + s22 * V i = lam i * ay i)
    (hm : ∀ i, U i * ax i + V i * ay i ≤ M) : tau ≤ M := by
  let p : Fin 3 → Fin 3 := ![f, mm, l]
  have hp : ∀ w : Fin 3 → ℝ, w (p 0) + w (p 1) + w (p 2) = w 0 + w 1 + w 2 := by
    intro w; exact perm_sum w hfm hfl hml
  have p0 : p 0 = f := rfl
  have p1 : p 1 = mm := rfl
  have p2 : p 2 = l := rfl
  refine compare_pattern (U ∘ p) (V ∘ p) (ax ∘ p) (ay ∘ p) (lam ∘ p) s11 s12 s22 M
    (ax mm) (ay mm) 1 ?_ ?_ ?_ he (by norm_num) ?_ ?_ ?_ h11 h22 hd (fun i => hlam _) ?_
    (fun i => hSx _) (fun i => hSy _) (fun i => hm _)
  · have := hp (fun i => U i ^ 2); simp only [Function.comp] at this ⊢; linarith
  · have := hp (fun i => V i ^ 2); simp only [Function.comp] at this ⊢; linarith
  · have := hp (fun i => U i * V i); simp only [Function.comp] at this ⊢; linarith
  · simp only [Function.comp, p0]; rw [hf.1, hf.2]; constructor <;> ring
  · exact ⟨rfl, rfl⟩
  · simp only [Function.comp, p2]; rw [hl'.1, hl'.2]; constructor <;> ring
  · have := hp lam; simp only [Function.comp] at this ⊢; linarith

/-! ## Decagon index arithmetic -/

lemma sin_three_fifths : sin (3 * π / 5) = cos (π / 10) := by
  rw [show 3 * π / 5 = π / 10 + π / 2 by ring, sin_add_pi_div_two]

lemma angle_congr {K K' : ℤ} (d : ℤ) (h : K' % 10 = (K + d) % 10) :
    cos (K' * π / 5) = cos (K * π / 5 + d * π / 5) ∧
      sin (K' * π / 5) = sin (K * π / 5 + d * π / 5) := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, K' = K + d + 10 * t := ⟨(K' - (K + d)) / 10, by omega⟩
  have e : (K' : ℝ) * π / 5 = (K * π / 5 + d * π / 5) + t * (2 * π) := by
    rw [ht]; push_cast; ring
  rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

lemma shift_minus3 {K K' : ℤ} (h : K' % 10 = (K - 3) % 10) :
    cos (K' * π / 5) = -sin (π / 10) * cos (K * π / 5) + cos (π / 10) * sin (K * π / 5) ∧
    sin (K' * π / 5) = -sin (π / 10) * sin (K * π / 5) - cos (π / 10) * cos (K * π / 5) := by
  obtain ⟨h1, h2⟩ := angle_congr (-3) (by rw [h]; ring_nf)
  rw [h1, h2]
  have e : (K : ℝ) * π / 5 + ((-3 : ℤ) : ℝ) * π / 5 = K * π / 5 - 3 * π / 5 := by
    push_cast; ring
  rw [e, cos_sub, sin_sub, cos_three_fifths, sin_three_fifths]
  constructor <;> ring

lemma shift_plus3 {K K' : ℤ} (h : K' % 10 = (K + 3) % 10) :
    cos (K' * π / 5) = -sin (π / 10) * cos (K * π / 5) - cos (π / 10) * sin (K * π / 5) ∧
    sin (K' * π / 5) = -sin (π / 10) * sin (K * π / 5) + cos (π / 10) * cos (K * π / 5) := by
  obtain ⟨h1, h2⟩ := angle_congr 3 h
  rw [h1, h2]
  have e : (K : ℝ) * π / 5 + ((3 : ℤ) : ℝ) * π / 5 = K * π / 5 + 3 * π / 5 := by
    push_cast; ring
  rw [e, cos_add, sin_add, cos_three_fifths, sin_three_fifths]
  constructor <;> ring

lemma sin_res {d : ℤ} :
    ((d % 10 = 3 ∨ d % 10 = 4) → 0 < sin (d * π / 5)) ∧
      ((d % 10 = 6 ∨ d % 10 = 7) → sin (d * π / 5) < 0) := by
  have hpi := pi_pos
  have e : (d : ℝ) * π / 5 = 0 + (((d - 0) % 10 : ℤ) : ℝ) * π / 5
      + (((d - 0) / 10 : ℤ) : ℝ) * (2 * π) := by
    have := angle_split d 0 0; simpa using this
  rw [e, sin_add_int_mul_two_pi, zero_add, sub_zero]
  constructor
  · rintro (h | h) <;> rw [h] <;> apply sin_pos_of_pos_of_lt_pi <;> push_cast <;> linarith
  · rintro (h | h) <;> rw [h]
    · rw [show ((6 : ℤ) : ℝ) * π / 5 = π / 5 + π by push_cast; ring, sin_add_pi, neg_lt_zero]
      apply sin_pos_of_pos_of_lt_pi <;> linarith
    · rw [show ((7 : ℤ) : ℝ) * π / 5 = 2 * π / 5 + π by push_cast; ring, sin_add_pi,
        neg_lt_zero]
      apply sin_pos_of_pos_of_lt_pi <;> linarith

lemma det_dirs (A B : ℤ) :
    cos (A * π / 5) * sin (B * π / 5) - sin (A * π / 5) * cos (B * π / 5)
      = sin ((B - A : ℤ) * π / 5) := by
  have : ((B - A : ℤ) : ℝ) * π / 5 = B * π / 5 - A * π / 5 := by push_cast; ring
  rw [this, sin_sub]; ring

end Width
end NgonsOnCube
