import NgonsOnCube.Defs

/-!
# Basic facts about the model

* `RegPoly.sqDist_vertex`, `RegPoly.eDist_vertex_succ`: the side length `2 R sin(π/n)`
  is the Euclidean distance between consecutive vertices, which justifies `RegPoly.side`.
* `RegPoly.vertex_add_n`, `RegPoly.vertex_emod`: vertex indices are periodic mod `n`.
* `RegPoly.sum_sq_coeffs`: `∑ᵢ (aᵢ² + bᵢ²) = 2R²`, used by every uniqueness proof.
* `inscribed_of`: a convenient sufficient condition for `Inscribed`.
-/

noncomputable section

open Real

namespace NgonsOnCube

lemma dot_comm (p q : Pt) : dot p q = dot q p := by unfold dot; ring

namespace RegPoly

variable {n : ℕ} (P : RegPoly n)

lemma vertex_apply (j : ℤ) (i : Fin 3) :
    P.vertex j i = P.c i + cos (angle n j) * P.a i + sin (angle n j) * P.b i := by
  simp [vertex]

/-- Squared distance between two vertices. -/
lemma sqDist_vertex (j k : ℤ) :
    sqDist (P.vertex j) (P.vertex k) = 2 * P.R ^ 2 * (1 - cos (angle n j - angle n k)) := by
  have ha := P.a_sq
  have hb := P.b_sq
  have hab := P.ab
  have hj := sin_sq_add_cos_sq (angle n j)
  have hk := sin_sq_add_cos_sq (angle n k)
  simp only [sqDist, dot, vertex, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at ha hb hab ⊢
  rw [cos_sub]
  linear_combination
    (cos (angle n j) - cos (angle n k)) ^ 2 * ha
    + 2 * (cos (angle n j) - cos (angle n k)) * (sin (angle n j) - sin (angle n k)) * hab
    + (sin (angle n j) - sin (angle n k)) ^ 2 * hb
    + P.R ^ 2 * hj + P.R ^ 2 * hk

lemma angle_succ (hn : n ≠ 0) (j : ℤ) : angle n (j + 1) - angle n j = 2 * π / n := by
  unfold angle
  push_cast
  field_simp
  ring

/-- **The side length is the distance between consecutive vertices.** -/
theorem eDist_vertex_succ (hn : n ≠ 0) (j : ℤ) :
    eDist (P.vertex (j + 1)) (P.vertex j) = P.side := by
  unfold eDist side
  rw [sqDist_vertex, angle_succ hn]
  have h2 : 2 * π / n = 2 * (π / n) := by ring
  rw [h2, cos_two_mul]
  have hs : 0 ≤ sin (π / n) := by
    apply sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
  have hsq : 2 * P.R ^ 2 * (1 - (2 * cos (π / n) ^ 2 - 1)) = (2 * P.R * sin (π / n)) ^ 2 := by
    have := sin_sq_add_cos_sq (π / n)
    linear_combination (-4 * P.R ^ 2) * this
  rw [hsq, sqrt_sq]
  have := P.R_pos
  positivity

lemma angle_add_mul_n (hn : n ≠ 0) (j m : ℤ) :
    angle n (j + m * n) = angle n j + m * (2 * π) := by
  unfold angle
  push_cast
  field_simp

lemma vertex_add_mul_n (hn : n ≠ 0) (j m : ℤ) : P.vertex (j + m * n) = P.vertex j := by
  simp only [vertex, angle_add_mul_n hn, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma vertex_add_n (hn : n ≠ 0) (j : ℤ) : P.vertex (j + n) = P.vertex j := by
  simpa using P.vertex_add_mul_n hn j 1

/-- Vertex indices only matter mod `n`. -/
lemma vertex_emod (hn : n ≠ 0) (j : ℤ) : P.vertex j = P.vertex (j % n) := by
  conv_lhs => rw [← Int.emod_add_ediv_mul j n]
  exact P.vertex_add_mul_n hn _ _

/-- The coefficient vectors of the three coordinates carry total squared length `2R²`. -/
lemma sum_sq_coeffs :
    (P.a 0 ^ 2 + P.b 0 ^ 2) + (P.a 1 ^ 2 + P.b 1 ^ 2) + (P.a 2 ^ 2 + P.b 2 ^ 2)
      = 2 * P.R ^ 2 := by
  have ha := P.a_sq
  have hb := P.b_sq
  simp only [dot] at ha hb
  linear_combination ha + hb

end RegPoly

/-- A sufficient condition for `Inscribed`: the vertices `0, …, n-1` lie in the cube and
each has a coordinate equal to `0` or `1`, and for each axis two vertices differ in that
coordinate. -/
theorem inscribed_of {n : ℕ} (hn : n ≠ 0) (P : RegPoly n)
    (hcube : ∀ j : ℤ, 0 ≤ j → j < n → InCube (P.vertex j))
    (hface : ∀ j : ℤ, 0 ≤ j → j < n → ∃ i : Fin 3, P.vertex j i = 0 ∨ P.vertex j i = 1)
    (hspread : ∀ i : Fin 3, ∃ j k : ℤ, P.vertex j i ≠ P.vertex k i) :
    Inscribed P := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨fun j => ?_, ?_⟩
  · rw [P.vertex_emod hn j]
    have h0 := Int.emod_nonneg j hn'.ne'
    have h1 := Int.emod_lt_of_pos j hn'
    obtain ⟨i, hi⟩ := hface _ h0 h1
    rcases hi with hi | hi
    · exact ⟨⟨i, false⟩, hcube _ h0 h1, by simp [Face.level, hi]⟩
    · exact ⟨⟨i, true⟩, hcube _ h0 h1, by simp [Face.level, hi]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨j, k, hjk⟩ := hspread f.axis
    exact hjk ((hf j).2.trans (hf k).2.symm)

/-- Variant of `inscribed_of`: for each axis and each level `0` or `1`, some vertex
avoids that level. -/
theorem inscribed_of' {n : ℕ} (hn : n ≠ 0) (P : RegPoly n)
    (hcube : ∀ j : ℤ, 0 ≤ j → j < n → InCube (P.vertex j))
    (hface : ∀ j : ℤ, 0 ≤ j → j < n → ∃ i : Fin 3, P.vertex j i = 0 ∨ P.vertex j i = 1)
    (havoid : ∀ i : Fin 3, ∀ v : ℝ, (v = 0 ∨ v = 1) → ∃ j : ℤ, P.vertex j i ≠ v) :
    Inscribed P := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨fun j => ?_, ?_⟩
  · rw [P.vertex_emod hn j]
    have h0 := Int.emod_nonneg j hn'.ne'
    have h1 := Int.emod_lt_of_pos j hn'
    obtain ⟨i, hi⟩ := hface _ h0 h1
    rcases hi with hi | hi
    · exact ⟨⟨i, false⟩, hcube _ h0 h1, by simp [Face.level, hi]⟩
    · exact ⟨⟨i, true⟩, hcube _ h0 h1, by simp [Face.level, hi]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨j, hj⟩ := havoid f.axis f.level (by unfold Face.level; split <;> simp)
    exact hj (hf j).2

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  exact (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i

lemma face_level_cases (f : Face) : f.level = 0 ∨ f.level = 1 := by
  cases f with
  | mk i top => cases top <;> simp [Face.level]

lemma face_eq_of_axis_level {f g : Face} (hi : f.axis = g.axis)
    (hv : f.level = g.level) : f = g := by
  cases f with
  | mk i a =>
    cases g with
    | mk j b =>
      cases a <;> cases b <;> simp_all [Face.level]

end NgonsOnCube
