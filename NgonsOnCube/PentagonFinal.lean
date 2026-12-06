import NgonsOnCube.PentagonBound
import NgonsOnCube.WidthMain

/-!
# The pentagon classification, unconditionally

`decagonWidth` (in `WidthMain.lean`) proves `Claim.decagonWidth`, so the conditional theorems
of `PentagonBound.lean` give

* `table5 : Claim.table5`, i.e. `SideLengths 5 = Set.Ioc 0 sPentMax` (Table 1);
* `largestPentagon : Claim.largestPentagon`, i.e. Theorem `thm:pentagonsizes`, with the
  paper's radical endpoint `sPentMax = (√2 + √6 + √10 − √30)/2`.

`decagonWidth_sharp` and `decagonWidthSharp` check the sharpness assertion of paper lines 3332–3334: for the
orthonormal vectors `A = (−e₁ + e₂)/√2`, `B = −k₀ (e₁ + e₂)/√2 + w₀ e₃` of line 3311, the
decagon `A cos (jπ/5) + B sin (jπ/5)` has largest absolute coordinate exactly `τ`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- **Table 1, `n = 5`.** -/
theorem table5 : Claim.table5 := table5_of_width decagonWidth

/-- **Theorem `thm:pentagonsizes`** (paper line 2045). -/
theorem largestPentagon : Claim.largestPentagon := largestPentagon_of_width decagonWidth

namespace Width

/-- The vector `A` of paper line 3311. -/
def Aopt : Pt := ![-(√2 / 2), √2 / 2, 0]

/-- The vector `B` of paper line 3311. -/
def Bopt : Pt := ![-(k0 * (√2 / 2)), -(k0 * (√2 / 2)), w0]

lemma opt_frame : IsFrame Aopt Bopt := by
  have h2 := sq2
  have hk := k0_sq_add_w0_sq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dot, Aopt, Bopt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · linear_combination (1 / 2 : ℝ) * h2
  · linear_combination (k0 ^ 2 / 2) * h2 + hk
  · ring

/-- The ten decagon directions, with the bounds needed for sharpness. -/
lemma dec_bounds (d : ℤ) (hd0 : 0 ≤ d) (hd1 : d < 10) :
    |cos (d * π / 5) + k0 * sin (d * π / 5)| ≤ √2 * tau ∧
    |cos (d * π / 5) - k0 * sin (d * π / 5)| ≤ √2 * tau ∧
    |sin (d * π / 5)| ≤ cos (π / 10) := by
  obtain ⟨k1, k2⟩ := k0_bounds
  obtain ⟨s1, s2⟩ := s_bounds
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨C1, C2⟩ := C_bounds
  obtain ⟨S1, S2⟩ := S_bounds
  obtain ⟨t1, t2⟩ := tau_bounds
  obtain ⟨r1, r2⟩ := b2
  have hk0 := k0_mul
  have hrt : 1.1286 < √2 * tau := by nlinarith
  have key : ∀ x y : ℝ, cos (d * π / 5) = x → sin (d * π / 5) = y →
      |x + k0 * y| ≤ √2 * tau ∧ |x - k0 * y| ≤ √2 * tau ∧ |y| ≤ cos (π / 10) →
      |cos (d * π / 5) + k0 * sin (d * π / 5)| ≤ √2 * tau ∧
      |cos (d * π / 5) - k0 * sin (d * π / 5)| ≤ √2 * tau ∧
      |sin (d * π / 5)| ≤ cos (π / 10) := by
    rintro x y hx hy h; rw [hx, hy]; exact h
  have b1 : ∀ x y : ℝ, |y| ≤ cos (π / 10) → |x| + k0 * |y| ≤ √2 * tau →
      |x + k0 * y| ≤ √2 * tau ∧ |x - k0 * y| ≤ √2 * tau ∧ |y| ≤ cos (π / 10) := by
    intro x y hy h
    refine ⟨?_, ?_, hy⟩
    · calc |x + k0 * y| ≤ |x| + |k0 * y| := abs_add_le _ _
        _ = |x| + k0 * |y| := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < k0 by linarith)]
        _ ≤ _ := h
    · calc |x - k0 * y| ≤ |x| + |k0 * y| := abs_sub _ _
        _ = |x| + k0 * |y| := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < k0 by linarith)]
        _ ≤ _ := h
  have hC : |cos (π / 5)| = cos (π / 5) := abs_of_pos (by linarith)
  have hS : |sin (π / 5)| = sin (π / 5) := abs_of_pos (by linarith)
  have hs : |sin (π / 10)| = sin (π / 10) := abs_of_pos (by linarith)
  have hc : |cos (π / 10)| = cos (π / 10) := abs_of_pos (by linarith)
  have pCS : ∀ x y : ℝ, |x| = cos (π / 5) → |y| = sin (π / 5) →
      |x + k0 * y| ≤ √2 * tau ∧ |x - k0 * y| ≤ √2 * tau ∧ |y| ≤ cos (π / 10) := by
    intro x y hx hy
    refine b1 x y (by rw [hy]; linarith) ?_
    rw [hx, hy]; linarith
  have psc : ∀ x y : ℝ, |x| = sin (π / 10) → |y| = cos (π / 10) →
      |x + k0 * y| ≤ √2 * tau ∧ |x - k0 * y| ≤ √2 * tau ∧ |y| ≤ cos (π / 10) := by
    intro x y hx hy
    refine b1 x y (by rw [hy]) ?_
    rw [hx, hy]; nlinarith
  have p10 : ∀ x : ℝ, |x| = 1 →
      |x + k0 * 0| ≤ √2 * tau ∧ |x - k0 * 0| ≤ √2 * tau ∧ |(0 : ℝ)| ≤ cos (π / 10) := by
    intro x hx
    refine b1 x 0 (by simp; linarith) ?_
    rw [hx]; simp; linarith
  interval_cases d
  · exact key 1 0 (by simp) (by simp) (p10 1 (by simp))
  · exact key _ _ ((trig_d 1).1 rfl).1 ((trig_d 1).1 rfl).2 (pCS _ _ hC hS)
  · exact key _ _ ((trig_d 2).2.2.1 rfl).1 ((trig_d 2).2.2.1 rfl).2 (psc _ _ hs hc)
  · refine key (-sin (π / 10)) (cos (π / 10)) ?_ ?_ (psc _ _ (by rw [abs_neg, hs]) hc)
    · rw [show ((3 : ℤ) : ℝ) * π / 5 = 3 * π / 5 by push_cast; ring, cos_three_fifths]
    · rw [show ((3 : ℤ) : ℝ) * π / 5 = 3 * π / 5 by push_cast; ring, sin_three_fifths]
  · exact key _ _ ((trig_d 4).2.2.2.1 rfl).1 ((trig_d 4).2.2.2.1 rfl).2
      (pCS _ _ (by rw [abs_neg, hC]) hS)
  · exact key _ _ ((trig_d 5).2.2.2.2.1 rfl).1 ((trig_d 5).2.2.2.2.1 rfl).2 (p10 (-1) (by simp))
  · exact key _ _ ((trig_d 6).2.2.2.2.2.1 rfl).1 ((trig_d 6).2.2.2.2.2.1 rfl).2
      (pCS _ _ (by rw [abs_neg, hC]) (by rw [abs_neg, hS]))
  · exact key _ _ ((trig_d 7).2.2.2.2.2.2 rfl).1 ((trig_d 7).2.2.2.2.2.2 rfl).2
      (psc _ _ (by rw [abs_neg, hs]) (by rw [abs_neg, hc]))
  · refine key (sin (π / 10)) (-cos (π / 10)) ?_ ?_ (psc _ _ hs (by rw [abs_neg, hc]))
    · rw [show ((8 : ℤ) : ℝ) * π / 5 = -(2 * π / 5) + 2 * π by push_cast; ring,
        cos_add_two_pi, cos_neg, cos_two_pi_div_five]
    · rw [show ((8 : ℤ) : ℝ) * π / 5 = -(2 * π / 5) + 2 * π by push_cast; ring,
        sin_add_two_pi, sin_neg, sin_two_pi_div_five]
  · refine key (cos (π / 5)) (-sin (π / 5)) ?_ ?_ (pCS _ _ hC (by rw [abs_neg, hS]))
    · rw [show ((9 : ℤ) : ℝ) * π / 5 = -(π / 5) + 2 * π by push_cast; ring,
        cos_add_two_pi, cos_neg]
    · rw [show ((9 : ℤ) : ℝ) * π / 5 = -(π / 5) + 2 * π by push_cast; ring,
        sin_add_two_pi, sin_neg]

lemma abs_opt (i : Fin 3) (j : Fin 10) : |dval Aopt Bopt i ((j : ℕ) : ℤ)| ≤ tau := by
  obtain ⟨h1, h2, h3⟩ := dec_bounds ((j : ℕ) : ℤ) (by positivity) (by have := j.2; omega)
  have hw := w0_mul
  obtain ⟨w1, _⟩ := w0_bounds
  obtain ⟨r1, _⟩ := b2
  set c := cos ((((j : ℕ) : ℤ) : ℝ) * π / 5)
  set s := sin ((((j : ℕ) : ℤ) : ℝ) * π / 5)
  have hr : |√2 / 2| = √2 / 2 := abs_of_pos (by positivity)
  have hr2 : √2 / 2 * (√2 * tau) = tau := by rw [← mul_assoc, show √2 / 2 * √2 = √2 ^ 2 / 2 by ring, sq2]; ring
  fin_cases i <;> simp only [dval, Aopt, Bopt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · rw [show c * -(√2 / 2) + s * -(k0 * (√2 / 2)) = -(√2 / 2 * (c + k0 * s)) by ring, abs_neg,
      abs_mul, hr, ← hr2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [show c * (√2 / 2) + s * -(k0 * (√2 / 2)) = √2 / 2 * (c - k0 * s) by ring,
      abs_mul, hr, ← hr2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [show c * 0 + s * w0 = w0 * s by ring, abs_mul, abs_of_pos (by linarith), ← hw]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)

/-- **Sharpness of the width bound** (paper lines 3332–3334). -/
theorem decagonWidth_sharp :
    dot Aopt Aopt = 1 ∧ dot Bopt Bopt = 1 ∧ dot Aopt Bopt = 0 ∧
      (∀ (i : Fin 3) (j : Fin 10),
        |(cos ((j : ℕ) * π / 5) • Aopt + sin ((j : ℕ) * π / 5) • Bopt) i| ≤ tau) ∧
      (∃ (i : Fin 3) (j : Fin 10),
        |(cos ((j : ℕ) * π / 5) • Aopt + sin ((j : ℕ) * π / 5) • Bopt) i| = tau) := by
  obtain ⟨h1, h2, h3⟩ := opt_frame
  have hval : ∀ (i : Fin 3) (j : Fin 10),
      (cos ((j : ℕ) * π / 5) • Aopt + sin ((j : ℕ) * π / 5) • Bopt) i
        = dval Aopt Bopt i ((j : ℕ) : ℤ) := by
    intro i j; simp [dval]
  refine ⟨h1, h2, h3, fun i j => by rw [hval]; exact abs_opt i j, ?_⟩
  obtain ⟨i, j, hj⟩ := mval_attained Aopt Bopt
  have hge := width_ge opt_frame
  have h0 : 0 ≤ j % 10 := Int.emod_nonneg j (by norm_num)
  have h10 : j % 10 < 10 := Int.emod_lt_of_pos j (by norm_num)
  refine ⟨i, ⟨(j % 10).toNat, by omega⟩, ?_⟩
  rw [hval]
  have e : ((((⟨(j % 10).toNat, by omega⟩ : Fin 10) : ℕ) : ℤ)) = j % 10 := by
    simp [Int.toNat_of_nonneg h0]
  rw [e, ← dval_emod, hj]
  have hle := abs_opt i ⟨(j % 10).toNat, by omega⟩
  rw [e, ← dval_emod, hj] at hle
  have hpos : 0 ≤ mval Aopt Bopt := le_trans (by linarith [tau_bounds.1]) hge
  rw [abs_of_nonneg hpos] at hle ⊢
  exact le_antisymm hle hge

end Width

/-- **Sharpness of the width bound**, in the form `Claim.decagonWidthSharp` (lines 3332–3334). -/
theorem decagonWidthSharp : Claim.decagonWidthSharp := by
  have h12 : (1 : ℝ) / √2 = √2 / 2 := by
    have h := Width.sq2
    have hp : 0 < √2 := by positivity
    field_simp
    linarith
  have hA : (![-1 / √2, 1 / √2, 0] : Pt) = Width.Aopt := by
    rw [show (-1 : ℝ) / √2 = -(√2 / 2) by rw [neg_div, h12], h12]; rfl
  have hB : (![-((√2 * tau - cos (π / 5)) / sin (π / 5)) / √2,
      -((√2 * tau - cos (π / 5)) / sin (π / 5)) / √2, tau / cos (π / 10)] : Pt)
      = Width.Bopt := by
    have e : -((√2 * tau - cos (π / 5)) / sin (π / 5)) / √2 = -(Width.k0 * (√2 / 2)) := by
      rw [neg_div, div_eq_mul_one_div, h12]; rfl
    rw [e]; rfl
  obtain ⟨h1, h2, h3, h4, ⟨i, j, hij⟩⟩ := Width.decagonWidth_sharp
  unfold Claim.decagonWidthSharp
  simp only []
  rw [hA, hB]
  refine ⟨h1, h2, h3, ⟨i, j, hij.symm⟩, ?_⟩
  rintro x ⟨i', j', rfl⟩
  exact h4 i' j'

end NgonsOnCube
