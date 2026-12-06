import NgonsOnCube.Octagon

/-!
# Octagon classification: the algebraic core (appendix `app:octagons`)

After normalisation (`OctagonClass.lean`), one axis carries the opposite edges
`{V₀, V₁}` (top) and `{V₄, V₅}` (bottom), so its coordinate is
`½ + ½ cos θ + ((√2−1)/2) sin θ`. The vertices `V₂, V₃, V₆, V₇` must then lie on faces of
the other two axes `X`, `Y`. An axis with coefficients `(c, a, b)` takes the values
`c ± a`, `c ± b`, `c ± (a+b)/√2`, `c ± (b−a)/√2` at the eight vertices.

`oct_core` runs the paper's case analysis (lines 3360–3409) on this data:
* `V₂, V₆` on one axis, plus `V₃` or `V₇` on it as well: that axis is a full second pair, the
  third axis vanishes, and `R² = 1 − √2/2` (side `√2 − 1`);
* `V₂, V₆` on one axis, `V₃, V₇` on the other: the tilted octagon. The frame equations factor
  as `(p + √2 q + ½)(p − √2 q − 3/2) = 0`, which leaves `R = cos(π/8) + 1/√2 − 1`;
* `{V₂, V₃}` and `{V₆, V₇}` as edges on the two axes: again `R² = 1 − √2/2`;
* every other pattern is impossible.

Throughout, `r = √2`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- The value is `0` or `1`, i.e. the vertex lies on a face of that axis. -/
def Lv (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- All eight values of the axis `(c, a, b)` lie in `[0, 1]`. -/
def OB (c a b : ℝ) : Prop :=
  0 ≤ c + a ∧ c + a ≤ 1 ∧ 0 ≤ c - a ∧ c - a ≤ 1 ∧
  0 ≤ c + b ∧ c + b ≤ 1 ∧ 0 ≤ c - b ∧ c - b ≤ 1 ∧
  0 ≤ c + (a + b) * (√2 / 2) ∧ c + (a + b) * (√2 / 2) ≤ 1 ∧
  0 ≤ c - (a + b) * (√2 / 2) ∧ c - (a + b) * (√2 / 2) ≤ 1 ∧
  0 ≤ c + (b - a) * (√2 / 2) ∧ c + (b - a) * (√2 / 2) ≤ 1 ∧
  0 ≤ c - (b - a) * (√2 / 2) ∧ c - (b - a) * (√2 / 2) ≤ 1

/-- A constant axis does not hold every vertex on one face. -/
def ND (c a b : ℝ) : Prop := a = 0 → b = 0 → c ≠ 0 ∧ c ≠ 1

section Axis

variable {c a b : ℝ}

lemma r_facts : √2 ^ 2 = 2 ∧ 1.414 < √2 ∧ √2 < 1.415 := ⟨sqrt2_sq, sqrt2_bounds⟩

/-- `V₂` and `V₆` on the same axis. -/
lemma ax_26 (hB : OB c a b) (hN : ND c a b) (h2 : Lv (c + b)) (h6 : Lv (c - b)) :
    c = 1 / 2 ∧ (b = 1 / 2 ∨ b = -1 / 2) := by
  obtain ⟨b1, b2, b3, b4, -⟩ := hB
  rcases h2 with h2 | h2 <;> rcases h6 with h6 | h6
  · exact absurd (hN (by linarith) (by linarith)) (by intro h; exact h.1 (by linarith))
  · exact ⟨by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact absurd (hN (by linarith) (by linarith)) (by intro h; exact h.2 (by linarith))

/-- `V₃` and `V₇` on the same axis. -/
lemma ax_37 (hB : OB c a b) (hN : ND c a b) (h3 : Lv (c + (b - a) * (√2 / 2)))
    (h7 : Lv (c - (b - a) * (√2 / 2))) :
    c = 1 / 2 ∧ ((b - a) * (√2 / 2) = 1 / 2 ∨ (b - a) * (√2 / 2) = -1 / 2) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := hB
  rcases h3 with h3 | h3 <;> rcases h7 with h7 | h7
  · -- all values ≥ 0 and the (b−a) value is 0 at both ends: c = 0 and b = a, then a = b = 0
    have hc : c = 0 := by linarith
    have hba : (b - a) * (√2 / 2) = 0 := by linarith
    have hab : b = a := by
      have : (b - a) = 0 := by
        rcases mul_eq_zero.1 hba with h | h
        · exact h
        · nlinarith
      linarith
    have ha : a = 0 := by nlinarith
    exact absurd (hN ha (by linarith)) (by intro h; exact h.1 hc)
  · exact ⟨by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · have hc : c = 1 := by linarith
    have hba : (b - a) * (√2 / 2) = 0 := by linarith
    have hab : b = a := by
      have : (b - a) = 0 := by
        rcases mul_eq_zero.1 hba with h | h
        · exact h
        · nlinarith
      linarith
    have ha : a = 0 := by nlinarith
    exact absurd (hN ha (by linarith)) (by intro h; exact h.2 hc)

/-- If `V₂, V₆` and `V₃` (or `V₇`) lie on one axis, then `a = b(1 − √2)`. -/
lemma ax_full (hB : OB c a b) (hc : c = 1 / 2) (hb : b = 1 / 2 ∨ b = -1 / 2)
    (h37 : Lv (c + (b - a) * (√2 / 2)) ∨ Lv (c - (b - a) * (√2 / 2))) : a = b * (1 - √2) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, -⟩ := hB
  have key : (b - a) * (√2 / 2) = 1 / 2 ∨ (b - a) * (√2 / 2) = -1 / 2 := by
    rcases h37 with (h | h) | (h | h)
    · right; linarith
    · left; linarith
    · left; linarith
    · right; linarith
  -- (b − a) = ±√2/2, and |a| ≤ ½ excludes the far solution
  have e : ∀ t : ℝ, t * (√2 / 2) = 1 / 2 ∨ t * (√2 / 2) = -1 / 2 →
      t = √2 / 2 ∨ t = -(√2 / 2) := by
    intro t ht
    rcases ht with ht | ht
    · left; nlinarith
    · right; nlinarith
  rcases e _ key with h | h <;> rcases hb with hb | hb <;> subst hb
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- `{V₂, V₃}` on one axis, without `V₆`: an edge, so `a = b(1 − √2)`. -/
lemma ax_23 (hB : OB c a b) (h2 : Lv (c + b)) (h3 : Lv (c + (b - a) * (√2 / 2)))
    (h6 : ¬ Lv (c - b)) : a = b * (1 - √2) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, -, -, -, b13, b14, b15, b16⟩ := hB
  have same : b = (b - a) * (√2 / 2) := by
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · linarith
    · exfalso; apply h6; right; linarith
    · exfalso; apply h6; left; linarith
    · linarith
  nlinarith

/-- `{V₆, V₇}` on one axis, without `V₂`. -/
lemma ax_67 (hB : OB c a b) (h6 : Lv (c - b)) (h7 : Lv (c - (b - a) * (√2 / 2)))
    (h2 : ¬ Lv (c + b)) : a = b * (1 - √2) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, -, -, -, b13, b14, b15, b16⟩ := hB
  have same : b = (b - a) * (√2 / 2) := by
    rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7
    · linarith
    · exfalso; apply h2; right; linarith
    · exfalso; apply h2; left; linarith
    · linarith
  nlinarith

/-- `{V₂, V₇}` on one axis without `V₆` is impossible. -/
lemma ax_27 (hB : OB c a b) (hN : ND c a b) (h2 : Lv (c + b))
    (h7 : Lv (c - (b - a) * (√2 / 2))) (h6 : ¬ Lv (c - b)) : False := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, -, -, -, b13, b14, b15, b16⟩ := hB
  have same : b = -((b - a) * (√2 / 2)) := by
    rcases h2 with h2 | h2 <;> rcases h7 with h7 | h7
    · linarith
    · exfalso; apply h6; right; linarith
    · exfalso; apply h6; left; linarith
    · linarith
  have ha : a = b * (1 + √2) := by nlinarith
  rcases h2 with h2 | h2
  · -- bottom contact: b = −c ≤ 0 and a ≥ b
    have hb0 : b = 0 := by nlinarith
    exact (hN (by rw [ha, hb0]; ring) hb0).1 (by linarith)
  · have hb0 : b = 0 := by nlinarith
    exact (hN (by rw [ha, hb0]; ring) hb0).2 (by linarith)

/-- `{V₃, V₆}` on one axis without `V₂` is impossible. -/
lemma ax_36 (hB : OB c a b) (hN : ND c a b) (h3 : Lv (c + (b - a) * (√2 / 2)))
    (h6 : Lv (c - b)) (h2 : ¬ Lv (c + b)) : False := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, -, -, -, b13, b14, b15, b16⟩ := hB
  have same : -b = (b - a) * (√2 / 2) := by
    rcases h3 with h3 | h3 <;> rcases h6 with h6 | h6
    · linarith
    · exfalso; apply h2; left; linarith
    · exfalso; apply h2; right; linarith
    · linarith
  have ha : a = b * (1 + √2) := by nlinarith
  rcases h6 with h6 | h6
  · have hb0 : b = 0 := by nlinarith
    exact (hN (by rw [ha, hb0]; ring) hb0).1 (by linarith)
  · have hb0 : b = 0 := by nlinarith
    exact (hN (by rw [ha, hb0]; ring) hb0).2 (by linarith)

end Axis

/-! ### Frame equations -/

/-- Both remaining axes of edge type `a = b(1 − √2)`: then `R² = 1 − √2/2`. -/
lemma frame_E {aX bX aY bY : ℝ} (hX : aX = bX * (1 - √2)) (hY : aY = bY * (1 - √2))
    (E1 : (√2 - 1) / 2 + (aX ^ 2 - bX ^ 2) + (aY ^ 2 - bY ^ 2) = 0) :
    1 / 4 + aX ^ 2 + aY ^ 2 = 1 - √2 / 2 := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  subst hX hY
  have h : (√2 - 1) * (1 / 2 - 2 * (bX ^ 2 + bY ^ 2)) = 0 := by
    linear_combination E1 - (bX ^ 2 + bY ^ 2) * r2
  have hS : bX ^ 2 + bY ^ 2 = 1 / 4 := by
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  linear_combination (1 - √2) ^ 2 * hS + (1 / 4) * r2

/-- A full second pair on `X` forces the third axis to vanish. -/
lemma frame_full {aX bX aY bY : ℝ} (hX : aX = bX * (1 - √2)) (hb : bX ^ 2 = 1 / 4)
    (E1 : (√2 - 1) / 2 + (aX ^ 2 - bX ^ 2) + (aY ^ 2 - bY ^ 2) = 0)
    (E2 : (√2 - 1) / 4 + aX * bX + aY * bY = 0) : aY = bY * (1 - √2) := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  subst hX
  have h1 : aY ^ 2 = bY ^ 2 := by
    linear_combination E1 - (1 - 2 * √2 + √2 ^ 2 - 1) * hb + (-1 / 4) * r2
  have h2 : aY * bY = 0 := by linear_combination E2 - (1 - √2) * hb
  have ha : aY = 0 := by
    have : aY ^ 2 * aY ^ 2 = 0 := by
      calc aY ^ 2 * aY ^ 2 = aY ^ 2 * bY ^ 2 := by rw [h1]
        _ = (aY * bY) ^ 2 := by ring
        _ = 0 := by rw [h2]; ring
    have : aY ^ 2 = 0 := by simpa using this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hb0 : bY = 0 := by
    have : bY ^ 2 = 0 := by rw [← h1, ha]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [ha, hb0]; ring

/-- The tilted case: `V₂, V₆` on `X` and `V₃, V₇` on `Y` give `R = cos(π/8) + 1/√2 − 1`. -/
lemma frame_B2 {aX bX aY bY : ℝ} (hbX : bX = 1 / 2 ∨ bX = -1 / 2)
    (haX : |aX| ≤ (√2 - 1) / 2)
    (hbY : (bY - aY) * (√2 / 2) = 1 / 2 ∨ (bY - aY) * (√2 / 2) = -1 / 2) (haY : |aY| ≤ 1 / 2)
    (E1 : (√2 - 1) / 2 + (aX ^ 2 - bX ^ 2) + (aY ^ 2 - bY ^ 2) = 0)
    (E2 : (√2 - 1) / 4 + aX * bX + aY * bY = 0) :
    1 / 4 + aX ^ 2 + aY ^ 2 = oct6R ^ 2 := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  have hs := s8_sq
  obtain ⟨s1, s2⟩ := s8_bounds
  -- normalise the signs: p = ±aX, q = ±aY
  obtain ⟨p, hp, hpX, E1', E2'⟩ : ∃ p : ℝ, |p| ≤ (√2 - 1) / 2 ∧ aX ^ 2 = p ^ 2 ∧
      aX ^ 2 - bX ^ 2 = p ^ 2 - 1 / 4 ∧ aX * bX = p / 2 := by
    rcases hbX with h | h
    · exact ⟨aX, haX, rfl, by rw [h]; ring, by rw [h]; ring⟩
    · exact ⟨-aX, by rwa [abs_neg], by ring, by rw [h]; ring, by rw [h]; ring⟩
  have hbY' : bY - aY = √2 / 2 ∨ bY - aY = -(√2 / 2) := by
    rcases hbY with h | h
    · left; nlinarith
    · right; nlinarith
  obtain ⟨q, hq, hqY, E1'', E2''⟩ : ∃ q : ℝ, |q| ≤ 1 / 2 ∧ aY ^ 2 = q ^ 2 ∧
      aY ^ 2 - bY ^ 2 = q ^ 2 - (q + √2 / 2) ^ 2 ∧ aY * bY = q * (q + √2 / 2) := by
    rcases hbY' with h | h
    · exact ⟨aY, haY, rfl, by rw [show bY = aY + √2 / 2 by linarith], by
        rw [show bY = aY + √2 / 2 by linarith]⟩
    · exact ⟨-aY, by rwa [abs_neg], by ring, by rw [show bY = aY - √2 / 2 by linarith]; ring, by
        rw [show bY = aY - √2 / 2 by linarith]; ring⟩
  rw [abs_le] at hp hq
  rw [E1', E1''] at E1
  rw [E2', E2''] at E2
  -- factor: (p + √2 q + ½)(p − √2 q − 3/2) = 0
  have hfac : (p + √2 * q + 1 / 2) * (p - √2 * q - 3 / 2) = 0 := by
    linear_combination E1 - 2 * E2 + (1 / 4 - q ^ 2) * r2
  have hneg : p - √2 * q - 3 / 2 < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hq.1 (by linarith : (0 : ℝ) ≤ √2)]
  have hlin : p + √2 * q + 1 / 2 = 0 := (mul_eq_zero.1 hfac).resolve_right hneg.ne
  -- p solves p² + p + (2√2 − 3)/4 = 0, and p is the root near 0
  set s := sin (π / 8)
  have hquad : (p - (-1 + 2 * √2 * s) / 2) * (p - (-1 - 2 * √2 * s) / 2) = 0 := by
    linear_combination E1 + hlin - √2 ^ 2 * hs + ((√2 - 1) / 4) * r2
  have hrs : 1.414 * 0.382 < √2 * s := mul_lt_mul'' r1 s1 (by norm_num) (by norm_num)
  have hpos : 0 < p - (-1 - 2 * √2 * s) / 2 := by linarith
  have hpv : p = (-1 + 2 * √2 * s) / 2 := by
    have := (mul_eq_zero.1 hquad).resolve_right hpos.ne'
    linarith
  have hqv : q = -s := by
    have h : √2 * (q + s) = 0 := by rw [hpv] at hlin; linear_combination hlin
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  rw [hpX, hqY, hpv, hqv]
  unfold oct6R
  linear_combination (-(4 * s - 1) / 4) * r2 + (-2 * √2) * hs

/-! ### The case analysis -/

/-- `|a| ≤ (√2 − 1)/2` on an axis with `c = ½`, `b = ±½`. -/
lemma ax_bound_26 {c a b : ℝ} (hB : OB c a b) (hc : c = 1 / 2) (hb : b = 1 / 2 ∨ b = -1 / 2) :
    |a| ≤ (√2 - 1) / 2 := by
  obtain ⟨r2, r1, r3⟩ := r_facts
  obtain ⟨-, -, -, -, -, -, -, -, b9, b10, b11, b12, b13, b14, b15, b16⟩ := hB
  subst hc
  rw [abs_le]
  rcases hb with h | h <;> subst h <;> constructor <;> nlinarith

/-- `V₂, V₆` on `X`. -/
lemma oct_core_26 {cX aX bX cY aY bY : ℝ} (hX : OB cX aX bX) (hY : OB cY aY bY)
    (nY : ND cY aY bY) (nX : ND cX aX bX) (h2 : Lv (cX + bX)) (h6 : Lv (cX - bX))
    (c3 : Lv (cX + (bX - aX) * (√2 / 2)) ∨ Lv (cY + (bY - aY) * (√2 / 2)))
    (c7 : Lv (cX - (bX - aX) * (√2 / 2)) ∨ Lv (cY - (bY - aY) * (√2 / 2)))
    (E1 : (√2 - 1) / 2 + (aX ^ 2 - bX ^ 2) + (aY ^ 2 - bY ^ 2) = 0)
    (E2 : (√2 - 1) / 4 + aX * bX + aY * bY = 0) :
    1 / 4 + aX ^ 2 + aY ^ 2 = 1 - √2 / 2 ∨ 1 / 4 + aX ^ 2 + aY ^ 2 = oct6R ^ 2 := by
  obtain ⟨hc, hb⟩ := ax_26 hX nX h2 h6
  by_cases h37 : Lv (cX + (bX - aX) * (√2 / 2)) ∨ Lv (cX - (bX - aX) * (√2 / 2))
  · have ha := ax_full hX hc hb h37
    have hb2 : bX ^ 2 = 1 / 4 := by rcases hb with h | h <;> rw [h] <;> norm_num
    exact Or.inl (frame_E ha (frame_full ha hb2 E1 E2) E1)
  · push Not at h37
    obtain ⟨hcY, hvY⟩ := ax_37 hY nY (c3.resolve_left h37.1) (c7.resolve_left h37.2)
    refine Or.inr (frame_B2 hb (ax_bound_26 hX hc hb) hvY ?_ E1 E2)
    obtain ⟨b1, b2, b3, b4, -⟩ := hY
    rw [abs_le]; constructor <;> linarith

/-- If `V₃, V₇` share an axis that also holds `V₂` or `V₆`, it holds both. -/
lemma ax_37_26 {c a b : ℝ} (hB : OB c a b) (hN : ND c a b) (h3 : Lv (c + (b - a) * (√2 / 2)))
    (h7 : Lv (c - (b - a) * (√2 / 2))) (h : Lv (c + b) ∨ Lv (c - b)) :
    Lv (c + b) ∧ Lv (c - b) := by
  obtain ⟨hc, -⟩ := ax_37 hB hN h3 h7
  subst hc
  rcases h with (h | h) | (h | h)
  · exact ⟨Or.inl h, Or.inr (by linarith)⟩
  · exact ⟨Or.inr h, Or.inl (by linarith)⟩
  · exact ⟨Or.inr (by linarith), Or.inl h⟩
  · exact ⟨Or.inl (by linarith), Or.inr h⟩

/-- **The octagon core** (appendix `app:octagons`, lines 3360–3420). -/
theorem oct_core {cX aX bX cY aY bY : ℝ} (hX : OB cX aX bX) (hY : OB cY aY bY)
    (nX : ND cX aX bX) (nY : ND cY aY bY)
    (c2 : Lv (cX + bX) ∨ Lv (cY + bY)) (c6 : Lv (cX - bX) ∨ Lv (cY - bY))
    (c3 : Lv (cX + (bX - aX) * (√2 / 2)) ∨ Lv (cY + (bY - aY) * (√2 / 2)))
    (c7 : Lv (cX - (bX - aX) * (√2 / 2)) ∨ Lv (cY - (bY - aY) * (√2 / 2)))
    (E1 : (√2 - 1) / 2 + (aX ^ 2 - bX ^ 2) + (aY ^ 2 - bY ^ 2) = 0)
    (E2 : (√2 - 1) / 4 + aX * bX + aY * bY = 0) :
    1 / 4 + aX ^ 2 + aY ^ 2 = 1 - √2 / 2 ∨ 1 / 4 + aX ^ 2 + aY ^ 2 = oct6R ^ 2 := by
  have E1' : (√2 - 1) / 2 + (aY ^ 2 - bY ^ 2) + (aX ^ 2 - bX ^ 2) = 0 := by linarith
  have E2' : (√2 - 1) / 4 + aY * bY + aX * bX = 0 := by linarith
  have sw : ∀ t : ℝ, 1 / 4 + aY ^ 2 + aX ^ 2 = t → 1 / 4 + aX ^ 2 + aY ^ 2 = t :=
    fun t h => by linarith
  by_cases A : Lv (cX + bX) ∧ Lv (cX - bX)
  · exact oct_core_26 hX hY nY nX A.1 A.2 c3 c7 E1 E2
  by_cases B : Lv (cY + bY) ∧ Lv (cY - bY)
  · rcases oct_core_26 hY hX nX nY B.1 B.2 c3.symm c7.symm E1' E2' with h | h
    · exact Or.inl (sw _ h)
    · exact Or.inr (sw _ h)
  have C : ¬ (Lv (cX + (bX - aX) * (√2 / 2)) ∧ Lv (cX - (bX - aX) * (√2 / 2))) := by
    rintro ⟨h3, h7⟩
    apply A
    refine ax_37_26 hX nX h3 h7 ?_
    by_contra hn; push Not at hn
    exact B ⟨c2.resolve_left hn.1, c6.resolve_left hn.2⟩
  have D : ¬ (Lv (cY + (bY - aY) * (√2 / 2)) ∧ Lv (cY - (bY - aY) * (√2 / 2))) := by
    rintro ⟨h3, h7⟩
    apply B
    refine ax_37_26 hY nY h3 h7 ?_
    by_contra hn; push Not at hn
    exact A ⟨c2.resolve_right hn.1, c6.resolve_right hn.2⟩
  rcases c2 with x2 | y2 <;> rcases c6 with x6 | y6 <;> rcases c3 with x3 | y3 <;>
    rcases c7 with x7 | y7
  all_goals try first
    | exact absurd ⟨‹_›, ‹_›⟩ A
    | exact absurd ⟨‹_›, ‹_›⟩ B
    | exact absurd ⟨‹_›, ‹_›⟩ C
    | exact absurd ⟨‹_›, ‹_›⟩ D
  · exact Or.inl (frame_E (ax_23 hX x2 x3 (fun h => A ⟨x2, h⟩))
      (ax_67 hY y6 y7 (fun h => B ⟨h, y6⟩)) E1)
  · exact (ax_27 hX nX x2 x7 (fun h => A ⟨x2, h⟩)).elim
  · exact (ax_36 hX nX x3 x6 (fun h => A ⟨h, x6⟩)).elim
  · exact Or.inl (frame_E (ax_67 hX x6 x7 (fun h => A ⟨h, x6⟩))
      (ax_23 hY y2 y3 (fun h => B ⟨y2, h⟩)) E1)

end NgonsOnCube
