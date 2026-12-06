import NgonsOnCube.WidthCompare

/-!
# Frames of a plane and the decagon width function

A frame is an orthonormal pair `(U, V)` in `ℝ³`. Its decagon vectors are
`q_j = cos (jπ/5) U + sin (jπ/5) V` for `j : ℤ` (ten of them, with `q_{j+5} = −q_j`).
`dval U V i j` is coordinate `i` of `q_j` and `mval U V` is its maximum over
`i : Fin 3` and the ten indices `j`.

The rows `pᵢ = (Uᵢ, Vᵢ)` of the frame and the normal `n = U × V` satisfy
`Uᵢ Uⱼ + Vᵢ Vⱼ + nᵢ nⱼ = δᵢⱼ` (`row_rel`).

This file also proves that `mval` attains its minimum on the compact set of frames.
-/

noncomputable section

open Real

namespace NgonsOnCube
namespace Width

/-- `(U, V)` is an orthonormal pair. -/
def IsFrame (U V : Pt) : Prop := dot U U = 1 ∧ dot V V = 1 ∧ dot U V = 0

/-- Coordinate `i` of the decagon vector `q_j = cos (jπ/5) U + sin (jπ/5) V`. -/
def dval (U V : Pt) (i : Fin 3) (j : ℤ) : ℝ := cos (j * π / 5) * U i + sin (j * π / 5) * V i

/-- The largest coordinate of the ten decagon vectors. -/
def mval (U V : Pt) : ℝ :=
  (Finset.univ : Finset (Fin 3 × Fin 10)).sup' Finset.univ_nonempty
    (fun ij => dval U V ij.1 (ij.2.val : ℤ))

/-- The unit normal `U × V`. -/
def nrm (U V : Pt) : Pt := ![U 1 * V 2 - U 2 * V 1, U 2 * V 0 - U 0 * V 2, U 0 * V 1 - U 1 * V 0]

lemma nrm0 (U V : Pt) : nrm U V 0 = U 1 * V 2 - U 2 * V 1 := rfl
lemma nrm1 (U V : Pt) : nrm U V 1 = U 2 * V 0 - U 0 * V 2 := rfl
lemma nrm2 (U V : Pt) : nrm U V 2 = U 0 * V 1 - U 1 * V 0 := rfl

lemma IsFrame.sums {U V : Pt} (h : IsFrame U V) :
    U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 = 1 ∧ V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 = 1 ∧
      U 0 * V 0 + U 1 * V 1 + U 2 * V 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [dot] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Rows of the orthogonal matrix `[U V n]`: `Uᵢ Uⱼ + Vᵢ Vⱼ + nᵢ nⱼ = δᵢⱼ`. -/
theorem row_rel {U V : Pt} (h : IsFrame U V) (i j : Fin 3) :
    U i * U j + V i * V j + nrm U V i * nrm U V j = if i = j then 1 else 0 := by
  obtain ⟨hUU, hVV, hUV⟩ := h.sums
  fin_cases i <;> fin_cases j <;> simp [nrm]
  · linear_combination (V 1 ^ 2 + V 2 ^ 2) * hUU + (1 - U 0 ^ 2) * hVV
      + (2 * U 0 * V 0 - (U 0 * V 0 + U 1 * V 1 + U 2 * V 2)) * hUV
  · linear_combination (-V 0 * V 1) * hUU + (-U 0 * U 1) * hVV + (U 0 * V 1 + U 1 * V 0) * hUV
  · linear_combination (-V 0 * V 2) * hUU + (-U 0 * U 2) * hVV + (U 0 * V 2 + U 2 * V 0) * hUV
  · linear_combination (-V 0 * V 1) * hUU + (-U 0 * U 1) * hVV + (U 0 * V 1 + U 1 * V 0) * hUV
  · linear_combination (V 0 ^ 2 + V 2 ^ 2) * hUU + (1 - U 1 ^ 2) * hVV
      + (2 * U 1 * V 1 - (U 0 * V 0 + U 1 * V 1 + U 2 * V 2)) * hUV
  · linear_combination (-V 1 * V 2) * hUU + (-U 1 * U 2) * hVV + (U 1 * V 2 + U 2 * V 1) * hUV
  · linear_combination (-V 0 * V 2) * hUU + (-U 0 * U 2) * hVV + (U 0 * V 2 + U 2 * V 0) * hUV
  · linear_combination (-V 1 * V 2) * hUU + (-U 1 * U 2) * hVV + (U 1 * V 2 + U 2 * V 1) * hUV
  · linear_combination (V 0 ^ 2 + V 1 ^ 2) * hUU + (1 - U 2 ^ 2) * hVV
      + (2 * U 2 * V 2 - (U 0 * V 0 + U 1 * V 1 + U 2 * V 2)) * hUV

lemma row_sq {U V : Pt} (h : IsFrame U V) (i : Fin 3) :
    U i ^ 2 + V i ^ 2 = 1 - nrm U V i ^ 2 := by
  have := row_rel h i i; simp at this; linarith

lemma row_off {U V : Pt} (h : IsFrame U V) {i j : Fin 3} (hij : i ≠ j) :
    U i * U j + V i * V j = -(nrm U V i * nrm U V j) := by
  have := row_rel h i j; simp [hij] at this; linarith

lemma nrm_sq_sum {U V : Pt} (h : IsFrame U V) :
    nrm U V 0 ^ 2 + nrm U V 1 ^ 2 + nrm U V 2 ^ 2 = 1 := by
  have h0 := row_sq h 0; have h1 := row_sq h 1; have h2 := row_sq h 2
  obtain ⟨hUU, hVV, _⟩ := h.sums
  linarith

/-! ## Periodicity of the decagon values -/

lemma angle_shift (j : ℤ) (t : ℤ) :
    ((j + 10 * t : ℤ) : ℝ) * π / 5 = (j : ℝ) * π / 5 + t * (2 * π) := by
  push_cast; ring

lemma dval_add_ten_mul (U V : Pt) (i : Fin 3) (j t : ℤ) :
    dval U V i (j + 10 * t) = dval U V i j := by
  unfold dval
  rw [angle_shift, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma dval_emod (U V : Pt) (i : Fin 3) (j : ℤ) : dval U V i j = dval U V i (j % 10) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv j 10]
  exact dval_add_ten_mul U V i _ _

lemma dval_congr (U V : Pt) (i : Fin 3) {j j' : ℤ} (h : j % 10 = j' % 10) :
    dval U V i j = dval U V i j' := by
  rw [dval_emod, h, ← dval_emod]

lemma dval_add_five (U V : Pt) (i : Fin 3) (j : ℤ) : dval U V i (j + 5) = -dval U V i j := by
  unfold dval
  have : ((j + 5 : ℤ) : ℝ) * π / 5 = (j : ℝ) * π / 5 + π := by push_cast; ring
  rw [this, cos_add_pi, sin_add_pi]; ring

lemma le_mval (U V : Pt) (i : Fin 3) (j : ℤ) : dval U V i j ≤ mval U V := by
  rw [dval_emod]
  have h0 : 0 ≤ j % 10 := Int.emod_nonneg j (by norm_num)
  have h1 : j % 10 < 10 := Int.emod_lt_of_pos j (by norm_num)
  let jj : Fin 10 := ⟨(j % 10).toNat, by omega⟩
  have hjj : ((jj.val : ℕ) : ℤ) = j % 10 := by simp [jj, Int.toNat_of_nonneg h0]
  rw [← hjj]
  exact Finset.le_sup' (fun ij : Fin 3 × Fin 10 => dval U V ij.1 (ij.2.val : ℤ))
    (Finset.mem_univ (i, jj))

lemma mval_attained (U V : Pt) : ∃ i : Fin 3, ∃ j : ℤ, dval U V i j = mval U V := by
  obtain ⟨ij, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin 3 × Fin 10))
    (fun ij : Fin 3 × Fin 10 => dval U V ij.1 (ij.2.val : ℤ))
  exact ⟨ij.1, ij.2.val, h.symm⟩

lemma mval_lt_of {U V : Pt} {M : ℝ} (h : ∀ i (j : ℤ), dval U V i j < M) : mval U V < M := by
  unfold mval
  rw [Finset.sup'_lt_iff]
  intro ij _
  exact h _ _

lemma mval_le_of {U V : Pt} {M : ℝ} (h : ∀ i (j : ℤ), dval U V i j ≤ M) : mval U V ≤ M := by
  unfold mval
  rw [Finset.sup'_le_iff]
  intro ij _
  exact h _ _

/-! ## Existence of a minimizing frame -/

def frames : Set (Pt × Pt) := {x | IsFrame x.1 x.2}

lemma continuous_dot : Continuous fun x : Pt × Pt => (dot x.1 x.1, dot x.2 x.2, dot x.1 x.2) := by
  unfold dot; fun_prop

lemma frames_closed : IsClosed frames := by
  have : frames = (fun x : Pt × Pt => (dot x.1 x.1, dot x.2 x.2, dot x.1 x.2)) ⁻¹' {(1, 1, 0)} := by
    ext x; simp [frames, IsFrame]
  rw [this]
  exact isClosed_singleton.preimage continuous_dot

lemma coord_le_one {U : Pt} (h : dot U U = 1) (i : Fin 3) : |U i| ≤ 1 := by
  simp only [dot] at h
  rw [abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (U 0), sq_nonneg (U 1),
    sq_nonneg (U 2)]

lemma frames_bounded : Bornology.IsBounded frames := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact coord_le_one h1 i
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact coord_le_one h2 i

lemma frames_compact : IsCompact frames :=
  Metric.isCompact_of_isClosed_isBounded frames_closed frames_bounded

lemma mval_continuous : Continuous fun x : Pt × Pt => mval x.1 x.2 := by
  unfold mval dval
  apply Continuous.finset_sup'_apply
  intro ij _
  fun_prop

lemma std_frame : IsFrame ![1, 0, 0] ![0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dot]

/-- A frame minimizing the largest decagon coordinate. -/
theorem exists_min_frame : ∃ U V : Pt, IsFrame U V ∧
    ∀ U' V' : Pt, IsFrame U' V' → mval U V ≤ mval U' V' := by
  obtain ⟨x, hx, hmin⟩ := frames_compact.exists_isMinOn ⟨(![1, 0, 0], ![0, 1, 0]), std_frame⟩
    mval_continuous.continuousOn
  exact ⟨x.1, x.2, hx, fun U' V' h => hmin (show (U', V') ∈ frames from h)⟩

/-! ## Flipping coordinate signs -/

/-- Multiply coordinate `i` by `σ i`. -/
def flip (σ : Fin 3 → ℝ) (U : Pt) : Pt := fun i => σ i * U i

lemma flip_frame {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i ^ 2 = 1) {U V : Pt} (h : IsFrame U V) :
    IsFrame (flip σ U) (flip σ V) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 := hσ 0; have e1 := hσ 1; have e2 := hσ 2
  simp only [IsFrame, dot, flip] at h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (U 0 ^ 2) * e0 + (U 1 ^ 2) * e1 + (U 2 ^ 2) * e2 + h1
  · linear_combination (V 0 ^ 2) * e0 + (V 1 ^ 2) * e1 + (V 2 ^ 2) * e2 + h2
  · linear_combination (U 0 * V 0) * e0 + (U 1 * V 1) * e1 + (U 2 * V 2) * e2 + h3

lemma dval_flip (σ : Fin 3 → ℝ) (U V : Pt) (i : Fin 3) (j : ℤ) :
    dval (flip σ U) (flip σ V) i j = σ i * dval U V i j := by
  unfold dval flip; ring

lemma mval_flip {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (U V : Pt) :
    mval (flip σ U) (flip σ V) = mval U V := by
  apply le_antisymm
  · apply mval_le_of
    intro i j
    rw [dval_flip]
    rcases hσ i with h | h
    · rw [h, one_mul]; exact le_mval U V i j
    · rw [h, neg_one_mul, ← dval_add_five]; exact le_mval U V i _
  · apply mval_le_of
    intro i j
    rcases hσ i with h | h
    · have := le_mval (flip σ U) (flip σ V) i j
      rw [dval_flip, h, one_mul] at this; exact this
    · have := le_mval (flip σ U) (flip σ V) i (j + 5)
      rw [dval_flip, h, dval_add_five] at this; linarith

lemma nrm_flip (σ : Fin 3 → ℝ) (U V : Pt) :
    nrm (flip σ U) (flip σ V) 0 = σ 1 * σ 2 * nrm U V 0 ∧
    nrm (flip σ U) (flip σ V) 1 = σ 0 * σ 2 * nrm U V 1 ∧
    nrm (flip σ U) (flip σ V) 2 = σ 0 * σ 1 * nrm U V 2 := by
  simp only [nrm, flip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by ring⟩

end Width
end NgonsOnCube
