import NgonsOnCube.Contact

/-!
# Squares (paper Sec. 6, appendix `app:parallel-square`)

* `squarePoly t` (lines 2893–2907): the image of the square
  `Q₁ = (¼,0,0), Q₂ = (0,1,¼), Q₃ = (¾,1,1), Q₄ = (1,0,¾)` under the homothety of
  ratio `t` centred at `Z = (0,0,1)`. Its side is `3√2 t/4`.
* `squareFamily`: every side in `(0, 3√2/4]` occurs.
-/

noncomputable section

open Real

namespace NgonsOnCube

lemma cos_angle_four (j : ℤ) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    cos (RegPoly.angle 4 j) = if j = 2 then -1 else 0 := by
  rcases hj with rfl | rfl | rfl <;> simp only [RegPoly.angle] <;> push_cast
  · rw [show 2 * π * 1 / 4 = π / 2 by ring, cos_pi_div_two]
  · rw [show 2 * π * 2 / 4 = π by ring, cos_pi]
  · rw [show 2 * π * 3 / 4 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; norm_num

lemma sin_angle_four (j : ℤ) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    sin (RegPoly.angle 4 j) = if j = 1 then 1 else if j = 3 then -1 else 0 := by
  rcases hj with rfl | rfl | rfl <;> simp only [RegPoly.angle] <;> push_cast
  · rw [show 2 * π * 1 / 4 = π / 2 by ring, sin_pi_div_two]
  · rw [show 2 * π * 2 / 4 = π by ring, sin_pi]
  · rw [show 2 * π * 3 / 4 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

/-- The four vertices of a square: `c + a`, `c + b`, `c − a`, `c − b`. -/
lemma square_vertices {P : RegPoly 4} (i : Fin 3) :
    P.vertex 0 i = P.c i + P.a i ∧ P.vertex 1 i = P.c i + P.b i ∧
    P.vertex 2 i = P.c i - P.a i ∧ P.vertex 3 i = P.c i - P.b i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [RegPoly.vertex_apply]
  · simp [angle_zero]
  · rw [cos_angle_four 1 (by norm_num), sin_angle_four 1 (by norm_num)]; norm_num
  · rw [cos_angle_four 2 (by norm_num), sin_angle_four 2 (by norm_num)]; norm_num; ring
  · rw [cos_angle_four 3 (by norm_num), sin_angle_four 3 (by norm_num)]; norm_num; ring

/-- The square of appendix `app:parallel-square`, scaled by `t` about `Z = (0,0,1)`. -/
def squarePoly (t : ℝ) (ht : 0 < t) : RegPoly 4 where
  c := ![t / 2, t / 2, 1 - t / 2]
  a := ![-(t / 4), -(t / 2), -(t / 2)]
  b := ![-(t / 2), t / 2, -(t / 4)]
  R := 3 * t / 4
  R_pos := by positivity
  a_sq := by simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
  b_sq := by simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
  ab := by simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- The vertices are `Z + t (Qₖ − Z)`. -/
lemma squarePoly_vertex (t : ℝ) (ht : 0 < t) :
    (squarePoly t ht).vertex 0 = ![t / 4, 0, 1 - t] ∧
    (squarePoly t ht).vertex 1 = ![0, t, 1 - 3 * t / 4] ∧
    (squarePoly t ht).vertex 2 = ![3 * t / 4, t, 1] ∧
    (squarePoly t ht).vertex 3 = ![t, 0, 1 - t / 4] := by
  have H := fun i => square_vertices (P := squarePoly t ht) i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;>
    simp only [(H i).1, (H i).2.1, (H i).2.2.1, (H i).2.2.2] <;>
    fin_cases i <;> simp [squarePoly] <;> ring

lemma squarePoly_side (t : ℝ) (ht : 0 < t) : (squarePoly t ht).side = 3 * √2 / 4 * t := by
  simp only [RegPoly.side, squarePoly]
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, sin_pi_div_four]; ring

lemma squarePoly_inscribed (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    Inscribed (squarePoly t ht) := by
  obtain ⟨h0, h1, h2, h3⟩ := squarePoly_vertex t ht
  apply inscribed_of (by norm_num)
  · intro j hj0 hj4
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [h0, h1, h2, h3] <;>
      intro i <;> fin_cases i <;> simp <;> constructor <;> linarith
  · intro j hj0 hj4
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl (by rw [h0]; simp)⟩
    · exact ⟨0, Or.inl (by rw [h1]; simp)⟩
    · exact ⟨2, Or.inr (by rw [h2]; simp)⟩
    · exact ⟨1, Or.inl (by rw [h3]; simp)⟩
  · intro i
    fin_cases i
    · exact ⟨0, 1, by rw [h0, h1]; simp; exact ht.ne'⟩
    · exact ⟨0, 1, by rw [h0, h1]; simp; exact ht.ne⟩
    · exact ⟨0, 2, by rw [h0, h2]; simp; linarith⟩

/-- **Parallel square family** (line 851). -/
theorem squareFamily : Claim.squareFamily := by
  rintro s ⟨hs, hs2⟩
  have hk : (0 : ℝ) < 3 * √2 / 4 := by positivity
  refine ⟨squarePoly (s / (3 * √2 / 4)) (by positivity),
    squarePoly_inscribed _ _ ((div_le_one hk).2 hs2), ?_⟩
  rw [squarePoly_side]
  field_simp

end NgonsOnCube
