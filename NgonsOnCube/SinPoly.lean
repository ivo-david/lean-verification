import NgonsOnCube.Rigid

/-!
# Polygons given by three sampled sinusoids

The paper's heptagon coordinates (appendix `app:heptagons`) all have the form
`xᵢ(Vⱼ) = cᵢ − Mᵢ cos(2π(j − zᵢ)/n)`. `sinPoly n M z c` is this polygon. It is a regular
`n`-gon as soon as the "tight frame" conditions
`∑ Mᵢ² cos(4πzᵢ/n) = 0` and `∑ Mᵢ² sin(4πzᵢ/n) = 0` hold, with `R² = (∑ Mᵢ²)/2`.
These are the conditions `|a|² = |b|²`, `a ⊥ b` of the coordinate test (lines 2935–2941).
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- Coefficient vector `a`: `aᵢ = −Mᵢ cos(2πzᵢ/n)`. -/
def sinA (n : ℕ) (M z : Fin 3 → ℝ) : Pt := fun i => -(M i * cos (2 * π * z i / n))
/-- Coefficient vector `b`: `bᵢ = −Mᵢ sin(2πzᵢ/n)`. -/
def sinB (n : ℕ) (M z : Fin 3 → ℝ) : Pt := fun i => -(M i * sin (2 * π * z i / n))

/-- The tight-frame conditions. -/
def TightFrame (n : ℕ) (M z : Fin 3 → ℝ) : Prop :=
  M 0 ^ 2 * cos (4 * π * z 0 / n) + M 1 ^ 2 * cos (4 * π * z 1 / n)
      + M 2 ^ 2 * cos (4 * π * z 2 / n) = 0 ∧
  M 0 ^ 2 * sin (4 * π * z 0 / n) + M 1 ^ 2 * sin (4 * π * z 1 / n)
      + M 2 ^ 2 * sin (4 * π * z 2 / n) = 0

lemma sin_frame_aux (x : ℝ) : cos x ^ 2 = (1 + cos (2 * x)) / 2 ∧
    sin x ^ 2 = (1 - cos (2 * x)) / 2 ∧ cos x * sin x = sin (2 * x) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_sq x]; ring
  · rw [sin_sq x, cos_sq x]; ring
  · rw [sin_two_mul]; ring

lemma sinA_sq {n : ℕ} {M z : Fin 3 → ℝ} {R : ℝ} (hT : TightFrame n M z)
    (hR : R ^ 2 = (M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2) / 2) : dot (sinA n M z) (sinA n M z) = R ^ 2 := by
  obtain ⟨h1, -⟩ := hT
  simp only [dot, sinA]
  have e : ∀ i, 4 * π * z i / n = 2 * (2 * π * z i / n) := fun i => by ring
  rw [e, e, e] at h1
  rw [hR]
  have a0 := (sin_frame_aux (2 * π * z 0 / n)).1
  have a1 := (sin_frame_aux (2 * π * z 1 / n)).1
  have a2 := (sin_frame_aux (2 * π * z 2 / n)).1
  linear_combination M 0 ^ 2 * a0 + M 1 ^ 2 * a1 + M 2 ^ 2 * a2 + (1 / 2) * h1

lemma sinB_sq {n : ℕ} {M z : Fin 3 → ℝ} {R : ℝ} (hT : TightFrame n M z)
    (hR : R ^ 2 = (M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2) / 2) : dot (sinB n M z) (sinB n M z) = R ^ 2 := by
  obtain ⟨h1, -⟩ := hT
  simp only [dot, sinB]
  have e : ∀ i, 4 * π * z i / n = 2 * (2 * π * z i / n) := fun i => by ring
  rw [e, e, e] at h1
  rw [hR]
  have a0 := (sin_frame_aux (2 * π * z 0 / n)).2.1
  have a1 := (sin_frame_aux (2 * π * z 1 / n)).2.1
  have a2 := (sin_frame_aux (2 * π * z 2 / n)).2.1
  linear_combination M 0 ^ 2 * a0 + M 1 ^ 2 * a1 + M 2 ^ 2 * a2 - (1 / 2) * h1

lemma sinAB {n : ℕ} {M z : Fin 3 → ℝ} (hT : TightFrame n M z) :
    dot (sinA n M z) (sinB n M z) = 0 := by
  obtain ⟨-, h2⟩ := hT
  simp only [dot, sinA, sinB]
  have e : ∀ i, 4 * π * z i / n = 2 * (2 * π * z i / n) := fun i => by ring
  rw [e, e, e] at h2
  have a0 := (sin_frame_aux (2 * π * z 0 / n)).2.2
  have a1 := (sin_frame_aux (2 * π * z 1 / n)).2.2
  have a2 := (sin_frame_aux (2 * π * z 2 / n)).2.2
  linear_combination M 0 ^ 2 * a0 + M 1 ^ 2 * a1 + M 2 ^ 2 * a2 + (1 / 2) * h2

/-- The polygon with coordinates `cᵢ − Mᵢ cos(2π(j − zᵢ)/n)`. -/
def sinPoly (n : ℕ) (M z c : Fin 3 → ℝ) (R : ℝ) (hR0 : 0 < R)
    (hR : R ^ 2 = (M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2) / 2) (hT : TightFrame n M z) : RegPoly n where
  c := c
  a := sinA n M z
  b := sinB n M z
  R := R
  R_pos := hR0
  a_sq := sinA_sq hT hR
  b_sq := sinB_sq hT hR
  ab := sinAB hT

lemma sinPoly_vertex {n : ℕ} (hn : n ≠ 0) {M z c : Fin 3 → ℝ} {R : ℝ} {hR0 : 0 < R}
    {hR : R ^ 2 = (M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2) / 2} {hT : TightFrame n M z} (j : ℤ) (i : Fin 3) :
    (sinPoly n M z c R hR0 hR hT).vertex j i = c i - M i * cos (2 * π * ((j : ℝ) - z i) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [RegPoly.vertex_apply]
  simp only [sinPoly, sinA, sinB]
  have e : 2 * π * ((j : ℝ) - z i) / n = RegPoly.angle n j - 2 * π * z i / n := by
    unfold RegPoly.angle; field_simp
  rw [e, cos_sub]; ring

lemma sinPoly_R {n : ℕ} {M z c : Fin 3 → ℝ} {R : ℝ} {hR0 : 0 < R}
    {hR : R ^ 2 = (M 0 ^ 2 + M 1 ^ 2 + M 2 ^ 2) / 2} {hT : TightFrame n M z} :
    (sinPoly n M z c R hR0 hR hT).R = R := rfl

/-! ### Sample bounds -/

/-- Samples at a half-integer offset never exceed `cos(π/n)`; this is `cos_le_of_half`. -/
lemma cos_sample_le_half {n : ℕ} (hn : 0 < n) (j : ℤ) {w : ℝ} {k : ℤ} (hw : w = k + 1 / 2) :
    cos (2 * π * ((j : ℝ) - w) / n) ≤ cos (π / n) :=
  cos_le_of_half hn (k := j - k - 1) (by rw [hw]; push_cast; ring)

/-- For odd `n` and an integer offset, the samples are at least `−cos(π/n)`. -/
lemma cos_sample_ge_int_odd {n : ℕ} (m : ℕ) (hm : n = 2 * m + 1) (j : ℤ) {w : ℝ} {k : ℤ}
    (hw : w = k) : -cos (π / n) ≤ cos (2 * π * ((j : ℝ) - w) / n) := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have h := cos_le_of_half hn (t := (j : ℝ) - w - n / 2) (k := j - k - m - 1)
    (by rw [hw, hnr]; push_cast; ring)
  have e : 2 * π * ((j : ℝ) - w - n / 2) / n = 2 * π * ((j : ℝ) - w) / n - π := by
    field_simp
  rw [e, cos_sub_pi] at h
  linarith

end NgonsOnCube
