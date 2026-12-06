import NgonsOnCube.Basic

/-!
# Regular polygons from a frame and a phase

The paper describes its polygons as `F(p) = c + p₁ A + p₂ B` applied to a unit polygon
whose first vertex need not be at angle `0` (appendix "A coordinate test for regularity",
lines 2935–2945). `RegPoly.ofFrame n c A B R ψ` packages this: vertex `j` is
`c + cos (2πj/n + ψ) A + sin (2πj/n + ψ) B`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- The regular `n`-gon `j ↦ c + cos (2πj/n + ψ) A + sin (2πj/n + ψ) B`. -/
def RegPoly.ofFrame (n : ℕ) (c A B : Pt) (R : ℝ) (hR : 0 < R) (hA : dot A A = R ^ 2)
    (hB : dot B B = R ^ 2) (hAB : dot A B = 0) (ψ : ℝ) : RegPoly n where
  c := c
  a := cos ψ • A + sin ψ • B
  b := (-sin ψ) • A + cos ψ • B
  R := R
  R_pos := hR
  a_sq := by
    have h := sin_sq_add_cos_sq ψ
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB hAB ⊢
    linear_combination cos ψ ^ 2 * hA + sin ψ ^ 2 * hB + 2 * cos ψ * sin ψ * hAB + R ^ 2 * h
  b_sq := by
    have h := sin_sq_add_cos_sq ψ
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB hAB ⊢
    linear_combination sin ψ ^ 2 * hA + cos ψ ^ 2 * hB - 2 * cos ψ * sin ψ * hAB + R ^ 2 * h
  ab := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB hAB ⊢
    linear_combination -(cos ψ * sin ψ) * hA + cos ψ * sin ψ * hB
      + (cos ψ ^ 2 - sin ψ ^ 2) * hAB

lemma RegPoly.ofFrame_vertex {n : ℕ} {c A B : Pt} {R : ℝ} {hR : 0 < R}
    {hA : dot A A = R ^ 2} {hB : dot B B = R ^ 2} {hAB : dot A B = 0} {ψ : ℝ}
    (j : ℤ) (i : Fin 3) :
    (RegPoly.ofFrame n c A B R hR hA hB hAB ψ).vertex j i
      = c i + cos (RegPoly.angle n j + ψ) * A i + sin (RegPoly.angle n j + ψ) * B i := by
  rw [RegPoly.vertex_apply]
  simp only [RegPoly.ofFrame, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [cos_add, sin_add]; ring

lemma RegPoly.ofFrame_R {n : ℕ} {c A B : Pt} {R : ℝ} {hR : 0 < R}
    {hA : dot A A = R ^ 2} {hB : dot B B = R ^ 2} {hAB : dot A B = 0} {ψ : ℝ} :
    (RegPoly.ofFrame n c A B R hR hA hB hAB ψ).R = R := rfl

end NgonsOnCube
