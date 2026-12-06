import NgonsOnCube.Misc

/-!
# Three-fold symmetric equiangular hexagons (appendix `app:heptagon-threefold`)

The paper (lines 2085 and 3336–3351) shows that a regular heptagon cannot be inscribed in a
hexagon with three-fold rotational symmetry and all interior angles `120°`.
`hept_not_threefold` (Misc.lean) proves this for the hexagon presented as the intersection
of three equal-width strips with normals spaced by `120°`. This file derives that strip
presentation from the geometric hypotheses and proves the statement for the hexagon itself.

* `ThreefoldHexagon`: a hexagon `V₀ … V₅` with counterclockwise labels whose sides have
  positive lengths `Lₖ` and directions `ψ + k·60°`. Consecutive sides turn by `60°`, so it is
  convex and every interior angle is `120°`. The hexagon is invariant under the rotation by
  `120°` about a point `O`, which maps `Vₖ` to `Vₖ₊₂`.
* `ThreefoldHexagon.strips`: its boundary lies in three strips of one common width `w > 0`
  with unit normals `ψ − 90° + i·120°`, and every boundary point lies on an edge of one
  of these strips.
* `no_heptagon_in_threefold_hexagon`: no regular heptagon has all seven vertices on the
  boundary of such a hexagon.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- The unit vector at angle `θ` in the plane. -/
def dir2 (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- The planar dot product. -/
def dot2 (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- Rotation of the plane by `120°` about the origin. -/
def rot120 (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos (2 * π / 3) * p.1 - sin (2 * π / 3) * p.2, sin (2 * π / 3) * p.1 + cos (2 * π / 3) * p.2)

/-- A convex equiangular hexagon with three-fold rotational symmetry. The labels are
counterclockwise. Side `k` runs from `V k` to `V (k+1)` with length `L k > 0` and direction
`ψ + k·60°`, so every exterior angle is `60°` and every interior angle is `120°`. The rotation
by `120°` about `O` maps each vertex `V k` to `V (k+2)`. -/
structure ThreefoldHexagon where
  V : Fin 6 → ℝ × ℝ
  ψ : ℝ
  L : Fin 6 → ℝ
  L_pos : ∀ k, 0 < L k
  edge : ∀ k : Fin 6, V (k + 1) = V k + L k • dir2 (ψ + ((k : ℕ) : ℝ) * (π / 3))
  O : ℝ × ℝ
  sym : ∀ k : Fin 6, V (k + 2) - O = rot120 (V k - O)

/-- `p` lies on the closed boundary of the hexagon with vertices `V`. -/
def OnHexBoundary (V : Fin 6 → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ k : Fin 6, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = V k + t • (V (k + 1) - V k)

/-- The strip normal number `i`, at angle `ψ − 90° + i·120°`. -/
def stripNormal (ψ : ℝ) (i : Fin 3) : ℝ × ℝ := dir2 (ψ - π / 2 + 2 * π * (i : ℕ) / 3)

private def hexA : Fin 6 → ℝ := ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2]
private def hexB : Fin 6 → ℝ := ![0, √3 / 2, √3 / 2, 0, -√3 / 2, -√3 / 2]

private lemma hexdir (ψ : ℝ) (k : Fin 6) :
    cos (ψ + ((k : ℕ) : ℝ) * (π / 3)) = cos ψ * hexA k - sin ψ * hexB k ∧
    sin (ψ + ((k : ℕ) : ℝ) * (π / 3)) = sin ψ * hexA k + cos ψ * hexB k := by
  rw [cos_add, sin_add]
  have c1 := cos_pi_div_three; have s1 := sin_pi_div_three
  have c2 : cos (2 * (π / 3)) = -1 / 2 := by
    rw [show 2 * (π / 3) = π - π / 3 by ring, cos_pi_sub, c1]; norm_num
  have s2 : sin (2 * (π / 3)) = √3 / 2 := by
    rw [show 2 * (π / 3) = π - π / 3 by ring, sin_pi_sub, s1]
  have c3 : cos (3 * (π / 3)) = -1 := by rw [show 3 * (π / 3) = π by ring, cos_pi]
  have s3 : sin (3 * (π / 3)) = 0 := by rw [show 3 * (π / 3) = π by ring, sin_pi]
  have c4 : cos (4 * (π / 3)) = -1 / 2 := by
    rw [show 4 * (π / 3) = π / 3 + π by ring, cos_add_pi, c1]; norm_num
  have s4 : sin (4 * (π / 3)) = -(√3 / 2) := by
    rw [show 4 * (π / 3) = π / 3 + π by ring, sin_add_pi, s1]
  have c5 : cos (5 * (π / 3)) = 1 / 2 := by
    rw [show 5 * (π / 3) = -(π / 3) + 2 * π by ring, cos_add_two_pi, cos_neg, c1]
  have s5 : sin (5 * (π / 3)) = -(√3 / 2) := by
    rw [show 5 * (π / 3) = -(π / 3) + 2 * π by ring, sin_add_two_pi, sin_neg, s1]
  fin_cases k <;> simp [hexA, hexB, c1, s1, c2, s2, c3, s3, c4, s4, c5, s5] <;>
    (try constructor) <;> first | (exact trivial) | ring

private lemma stripNormal_eq (ψ : ℝ) (i : Fin 3) :
    stripNormal ψ i = (sin (ψ + (((2 * i : ℕ)) : ℝ) * (π / 3)),
      -cos (ψ + (((2 * i : ℕ)) : ℝ) * (π / 3))) := by
  have e : ψ - π / 2 + 2 * π * ((i : ℕ) : ℝ) / 3 =
      (ψ + (((2 * i : ℕ)) : ℝ) * (π / 3)) - π / 2 := by push_cast; ring
  simp only [stripNormal, dir2, e, cos_sub_pi_div_two, sin_sub_pi_div_two]

set_option maxHeartbeats 4000000 in
/-- **Strip presentation.** The boundary of a three-fold symmetric equiangular hexagon lies in
three strips of a common positive width with normals `ψ − 90° + i·120°`, and each boundary
point is on an edge of one of the strips. -/
theorem ThreefoldHexagon.strips (H : ThreefoldHexagon) :
    ∃ w : ℝ, 0 < w ∧ ∃ l : Fin 3 → ℝ, ∀ p, OnHexBoundary H.V p →
      (∀ i, l i ≤ dot2 (stripNormal H.ψ i) p ∧ dot2 (stripNormal H.ψ i) p ≤ l i + w) ∧
      ∃ i, dot2 (stripNormal H.ψ i) p = l i ∨ dot2 (stripNormal H.ψ i) p = l i + w := by
  obtain ⟨V, ψ, L, hL, edge, O, sym⟩ := H
  simp only
  set C := cos ψ with hC
  set S := sin ψ with hS
  set r := √3 with hr_def
  have hcs : C ^ 2 + S ^ 2 - 1 = 0 := by rw [hC, hS, cos_sq_add_sin_sq]; ring
  have hcs' : C ^ 2 + S ^ 2 = 1 := by linarith
  have hr3 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let x : Fin 6 → ℝ := fun k => (V k).1
  let y : Fin 6 → ℝ := fun k => (V k).2
  have exy (k : Fin 6) : x (k + 1) = x k + L k * (C * hexA k - S * hexB k) ∧
      y (k + 1) = y k + L k * (S * hexA k + C * hexB k) := by
    have e := edge k
    obtain ⟨d1, d2⟩ := hexdir ψ k
    constructor
    · have := congrArg Prod.fst e
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, dir2] at this
      simp only [x, this, d1, ← hC, ← hS]
    · have := congrArg Prod.snd e
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, dir2] at this
      simp only [y, this, d2, ← hC, ← hS]
  have A0 : hexA 0 = 1 := rfl
  have A1 : hexA 1 = 1 / 2 := rfl
  have A2 : hexA 2 = -1 / 2 := rfl
  have A3 : hexA 3 = -1 := rfl
  have A4 : hexA 4 = -1 / 2 := rfl
  have A5 : hexA 5 = 1 / 2 := rfl
  have B0 : hexB 0 = 0 := rfl
  have B1 : hexB 1 = r / 2 := rfl
  have B2 : hexB 2 = r / 2 := rfl
  have B3 : hexB 3 = 0 := rfl
  have B4 : hexB 4 = -r / 2 := by simp [hexB, hr_def, neg_div]
  have B5 : hexB 5 = -r / 2 := by simp [hexB, hr_def, neg_div]
  obtain ⟨ex0, ey0⟩ := exy 0
  obtain ⟨ex1, ey1⟩ := exy 1
  obtain ⟨ex2, ey2⟩ := exy 2
  obtain ⟨ex3, ey3⟩ := exy 3
  obtain ⟨ex4, ey4⟩ := exy 4
  obtain ⟨ex5, ey5⟩ := exy 5
  rw [A0, B0] at ex0 ey0
  rw [A1, B1] at ex1 ey1
  rw [A2, B2] at ex2 ey2
  rw [A3, B3] at ex3 ey3
  rw [A4, B4] at ex4 ey4
  rw [A5, B5] at ex5 ey5
  rw [show (0 : Fin 6) + 1 = 1 from rfl] at ex0 ey0
  rw [show (1 : Fin 6) + 1 = 2 from rfl] at ex1 ey1
  rw [show (2 : Fin 6) + 1 = 3 from rfl] at ex2 ey2
  rw [show (3 : Fin 6) + 1 = 4 from rfl] at ex3 ey3
  rw [show (4 : Fin 6) + 1 = 5 from rfl] at ex4 ey4
  rw [show (5 : Fin 6) + 1 = 0 from rfl] at ex5 ey5
  -- The three strip functionals evaluated at the vertices.
  let P0 : Fin 6 → ℝ := fun m => S * x m + (-C) * y m
  let P1 : Fin 6 → ℝ := fun m => (C * r / 2 - S / 2) * x m + (C / 2 + S * r / 2) * y m
  let P2 : Fin 6 → ℝ := fun m => (-C * r / 2 - S / 2) * x m + (C / 2 - S * r / 2) * y m
  have st00 : P0 1 = P0 0 + L 0 * (0) := by
    simp only [P0]; linear_combination (S) * ex0 + (-C) * ey0
  have st01 : P0 2 = P0 1 + L 1 * (-r/2) := by
    simp only [P0]; linear_combination (S) * ex1 + (-C) * ey1 + (L 1 * (-r/2)) * hcs
  have st02 : P0 3 = P0 2 + L 2 * (-r/2) := by
    simp only [P0]; linear_combination (S) * ex2 + (-C) * ey2 + (L 2 * (-r/2)) * hcs
  have st03 : P0 4 = P0 3 + L 3 * (0) := by
    simp only [P0]; linear_combination (S) * ex3 + (-C) * ey3
  have st04 : P0 5 = P0 4 + L 4 * (r/2) := by
    simp only [P0]; linear_combination (S) * ex4 + (-C) * ey4 + (L 4 * (r/2)) * hcs
  have st05 : P0 0 = P0 5 + L 5 * (r/2) := by
    simp only [P0]; linear_combination (S) * ex5 + (-C) * ey5 + (L 5 * (r/2)) * hcs
  have st10 : P1 1 = P1 0 + L 0 * (r/2) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex0 + (C/2 + S*r/2) * ey0 + (L 0 * (r/2)) * hcs
  have st11 : P1 2 = P1 1 + L 1 * (r/2) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex1 + (C/2 + S*r/2) * ey1 + (L 1 * (r/2)) * hcs
  have st12 : P1 3 = P1 2 + L 2 * (0) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex2 + (C/2 + S*r/2) * ey2
  have st13 : P1 4 = P1 3 + L 3 * (-r/2) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex3 + (C/2 + S*r/2) * ey3 + (L 3 * (-r/2)) * hcs
  have st14 : P1 5 = P1 4 + L 4 * (-r/2) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex4 + (C/2 + S*r/2) * ey4 + (L 4 * (-r/2)) * hcs
  have st15 : P1 0 = P1 5 + L 5 * (0) := by
    simp only [P1]
    linear_combination (C*r/2 - S/2) * ex5 + (C/2 + S*r/2) * ey5
  have st20 : P2 1 = P2 0 + L 0 * (-r/2) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex0 + (C/2 - S*r/2) * ey0 + (L 0 * (-r/2)) * hcs
  have st21 : P2 2 = P2 1 + L 1 * (0) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex1 + (C/2 - S*r/2) * ey1
  have st22 : P2 3 = P2 2 + L 2 * (r/2) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex2 + (C/2 - S*r/2) * ey2 + (L 2 * (r/2)) * hcs
  have st23 : P2 4 = P2 3 + L 3 * (r/2) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex3 + (C/2 - S*r/2) * ey3 + (L 3 * (r/2)) * hcs
  have st24 : P2 5 = P2 4 + L 4 * (0) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex4 + (C/2 - S*r/2) * ey4
  have st25 : P2 0 = P2 5 + L 5 * (-r/2) := by
    simp only [P2]
    linear_combination (-C*r/2 - S/2) * ex5 + (C/2 - S*r/2) * ey5 + (L 5 * (-r/2)) * hcs
  -- Three-fold symmetry: alternate sides have equal lengths.
  have c23 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have s23 : sin (2 * π / 3) = r / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have symxy (k : Fin 6) : x (k + 2) - O.1 = -1 / 2 * (x k - O.1) - r / 2 * (y k - O.2) ∧
      y (k + 2) - O.2 = r / 2 * (x k - O.1) + -1 / 2 * (y k - O.2) := by
    have e := sym k
    constructor
    · have := congrArg Prod.fst e
      simp only [Prod.fst_sub, rot120, Prod.snd_sub, c23, s23] at this
      simpa only [x, y] using this
    · have := congrArg Prod.snd e
      simp only [Prod.snd_sub, rot120, Prod.fst_sub, c23, s23] at this
      simpa only [x, y] using this
  obtain ⟨sx0, sy0⟩ := symxy 0
  obtain ⟨sx1, sy1⟩ := symxy 1
  obtain ⟨sx2, sy2⟩ := symxy 2
  obtain ⟨sx3, sy3⟩ := symxy 3
  rw [show (0 : Fin 6) + 2 = 2 from rfl] at sx0 sy0
  rw [show (1 : Fin 6) + 2 = 3 from rfl] at sx1 sy1
  rw [show (2 : Fin 6) + 2 = 4 from rfl] at sx2 sy2
  rw [show (3 : Fin 6) + 2 = 5 from rfl] at sx3 sy3
  obtain ⟨sx4, sy4⟩ := symxy 4
  rw [show (4 : Fin 6) + 2 = 0 from rfl] at sx4 sy4
  -- `L (k+2) = L k`: compare side `k+2` with the rotated side `k`.
  have L20 : L 2 = L 0 := by
    have h1 : L 2 * (C * (-1/2) - S * (r/2)) = L 0 * (-1/2 * (C * (1) - S * (0)) - r/2 * (S * (1) + C * (0))) := by
      linear_combination -ex2 + sx1 - sx0 - 1/2 * ex0 - r/2 * ey0
    have h2 : L 2 * (S * (-1/2) + C * (r/2)) = L 0 * (r/2 * (C * (1) - S * (0)) - 1/2 * (S * (1) + C * (0))) := by
      linear_combination -ey2 + sy1 - sy0 + r/2 * ex0 - 1/2 * ey0
    linear_combination (-C/2 - S*r/2) * h1 + (C*r/2 - S/2) * h2 + (-(L 2 - L 0)*(r^2 + 1)/4) * hcs + (-(L 2 - L 0)/4) * hr3
  have L31 : L 3 = L 1 := by
    have h1 : L 3 * (C * (-1) - S * (0)) = L 1 * (-1/2 * (C * (1/2) - S * (r/2)) - r/2 * (S * (1/2) + C * (r/2))) := by
      linear_combination -ex3 + sx2 - sx1 - 1/2 * ex1 - r/2 * ey1
    have h2 : L 3 * (S * (-1) + C * (0)) = L 1 * (r/2 * (C * (1/2) - S * (r/2)) - 1/2 * (S * (1/2) + C * (r/2))) := by
      linear_combination -ey3 + sy2 - sy1 + r/2 * ex1 - 1/2 * ey1
    linear_combination (-C) * h1 + (-S) * h2 + ((-4*L 3 + L 1*r^2 + L 1)/4) * hcs + (L 1/4) * hr3
  have L42 : L 4 = L 2 := by
    have h1 : L 4 * (C * (-1/2) - S * (-r/2)) = L 2 * (-1/2 * (C * (-1/2) - S * (r/2)) - r/2 * (S * (-1/2) + C * (r/2))) := by
      linear_combination -ex4 + sx3 - sx2 - 1/2 * ex2 - r/2 * ey2
    have h2 : L 4 * (S * (-1/2) + C * (-r/2)) = L 2 * (r/2 * (C * (-1/2) - S * (r/2)) - 1/2 * (S * (-1/2) + C * (r/2))) := by
      linear_combination -ey4 + sy3 - sy2 + r/2 * ex2 - 1/2 * ey2
    linear_combination (-C/2 + S*r/2) * h1 + (-C*r/2 - S/2) * h2 + (-(2*L 4*r^2 + 2*L 4 - 3*L 2*r^2 + L 2)/8) * hcs + (-(2*L 4 - 3*L 2)/8) * hr3
  have L53 : L 5 = L 3 := by
    have h1 : L 5 * (C * (1/2) - S * (-r/2)) = L 3 * (-1/2 * (C * (-1) - S * (0)) - r/2 * (S * (-1) + C * (0))) := by
      linear_combination -ex5 + sx4 - sx3 - 1/2 * ex3 - r/2 * ey3
    have h2 : L 5 * (S * (1/2) + C * (-r/2)) = L 3 * (r/2 * (C * (-1) - S * (0)) - 1/2 * (S * (-1) + C * (0))) := by
      linear_combination -ey5 + sy4 - sy3 + r/2 * ex3 - 1/2 * ey3
    linear_combination (C/2 + S*r/2) * h1 + (-C*r/2 + S/2) * h2 + (-(L 5 - L 3)*(r^2 + 1)/4) * hcs + (-(L 5 - L 3)/4) * hr3
  have Lr (m : Fin 6) : 0 < L m * r := mul_pos (hL m) hr0
  have e20 : L 2 * r = L 0 * r := by rw [L20]
  have e31 : L 3 * r = L 1 * r := by rw [L31]
  have e42 : L 4 * r = L 2 * r := by rw [L42]
  have e53 : L 5 * r = L 3 * r := by rw [L53]
  have Lr0 := Lr 0; have Lr1 := Lr 1; have Lr2 := Lr 2
  have Lr3 := Lr 3; have Lr4 := Lr 4; have Lr5 := Lr 5
  refine ⟨r / 2 * (L 1 + L 2), by have := hL 1; have := hL 2; positivity,
    ![P0 3, P1 5, P2 1], ?_⟩
  have n0 : stripNormal ψ 0 = (S, -C) := by
    rw [stripNormal_eq]; simp [hC, hS]
  have n1 : stripNormal ψ 1 = (C * r / 2 - S / 2, C / 2 + S * r / 2) := by
    rw [stripNormal_eq]
    obtain ⟨d1, d2⟩ := hexdir ψ 2
    have e : ((2 * ((1 : Fin 3) : ℕ) : ℕ) : ℝ) = (((2 : Fin 6) : ℕ) : ℝ) := by norm_num
    rw [e, d1, d2, A2, B2]; ext <;> simp only [hC, hS] <;> ring
  have n2 : stripNormal ψ 2 = (-C * r / 2 - S / 2, C / 2 - S * r / 2) := by
    rw [stripNormal_eq]
    obtain ⟨d1, d2⟩ := hexdir ψ 4
    have e : ((2 * ((2 : Fin 3) : ℕ) : ℕ) : ℝ) = (((4 : Fin 6) : ℕ) : ℝ) := by norm_num
    rw [e, d1, d2, A4, B4]; ext <;> simp only [hC, hS] <;> ring
  clear exy symxy ex0 ey0 ex1 ey1 ex2 ey2 ex3 ey3 ex4 ey4 ex5 ey5 sx0 sy0 sx1 sy1 sx2 sy2
    sx3 sy3 sx4 sy4 edge sym A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 hcs hcs' hr3 c23 s23
  rintro p ⟨k, t, t0, t1, hp⟩
  have tL (m : Fin 6) : 0 ≤ t * (L m * r) ∧ t * (L m * r) ≤ L m * r :=
    ⟨mul_nonneg t0 (Lr m).le, by nlinarith [Lr m]⟩
  have all3 : ∀ q : Fin 3 → Prop, q 0 → q 1 → q 2 → ∀ i, q i := by
    intro q a b c i; fin_cases i <;> assumption
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 6) + 1 = 1 from rfl] at hp
    have px : p.1 = x 0 + t * (x 1 - x 0) := by rw [hp]; rfl
    have py : p.2 = y 0 + t * (y 1 - y 0) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 0 + t * (P0 1 - P0 0) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 0 + t * (P1 1 - P1 0) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 0 + t * (P2 1 - P2 0) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st00] at d0; rw [st10] at d1; rw [st20] at d2
    obtain ⟨u0, u1⟩ := tL 0
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 0, Or.inr ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  · rw [show (1 : Fin 6) + 1 = 2 from rfl] at hp
    have px : p.1 = x 1 + t * (x 2 - x 1) := by rw [hp]; rfl
    have py : p.2 = y 1 + t * (y 2 - y 1) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 1 + t * (P0 2 - P0 1) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 1 + t * (P1 2 - P1 1) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 1 + t * (P2 2 - P2 1) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st01] at d0; rw [st11] at d1; rw [st21] at d2
    obtain ⟨u0, u1⟩ := tL 1
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 2, Or.inl ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  · rw [show (2 : Fin 6) + 1 = 3 from rfl] at hp
    have px : p.1 = x 2 + t * (x 3 - x 2) := by rw [hp]; rfl
    have py : p.2 = y 2 + t * (y 3 - y 2) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 2 + t * (P0 3 - P0 2) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 2 + t * (P1 3 - P1 2) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 2 + t * (P2 3 - P2 2) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st02] at d0; rw [st12] at d1; rw [st22] at d2
    obtain ⟨u0, u1⟩ := tL 2
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 1, Or.inr ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  · rw [show (3 : Fin 6) + 1 = 4 from rfl] at hp
    have px : p.1 = x 3 + t * (x 4 - x 3) := by rw [hp]; rfl
    have py : p.2 = y 3 + t * (y 4 - y 3) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 3 + t * (P0 4 - P0 3) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 3 + t * (P1 4 - P1 3) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 3 + t * (P2 4 - P2 3) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st03] at d0; rw [st13] at d1; rw [st23] at d2
    obtain ⟨u0, u1⟩ := tL 3
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 0, Or.inl ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  · rw [show (4 : Fin 6) + 1 = 5 from rfl] at hp
    have px : p.1 = x 4 + t * (x 5 - x 4) := by rw [hp]; rfl
    have py : p.2 = y 4 + t * (y 5 - y 4) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 4 + t * (P0 5 - P0 4) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 4 + t * (P1 5 - P1 4) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 4 + t * (P2 5 - P2 4) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st04] at d0; rw [st14] at d1; rw [st24] at d2
    obtain ⟨u0, u1⟩ := tL 4
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 2, Or.inr ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  · rw [show (5 : Fin 6) + 1 = 0 from rfl] at hp
    have px : p.1 = x 5 + t * (x 0 - x 5) := by rw [hp]; rfl
    have py : p.2 = y 5 + t * (y 0 - y 5) := by rw [hp]; rfl
    have d0 : dot2 (stripNormal ψ 0) p = P0 5 + t * (P0 0 - P0 5) := by
      rw [n0]; show S * p.1 + -C * p.2 = _; rw [px, py]; ring
    have d1 : dot2 (stripNormal ψ 1) p = P1 5 + t * (P1 0 - P1 5) := by
      rw [n1]; show (C * r / 2 - S / 2) * p.1 + (C / 2 + S * r / 2) * p.2 = _
      rw [px, py]; ring
    have d2 : dot2 (stripNormal ψ 2) p = P2 5 + t * (P2 0 - P2 5) := by
      rw [n2]; show (-C * r / 2 - S / 2) * p.1 + (C / 2 - S * r / 2) * p.2 = _
      rw [px, py]; ring
    rw [st05] at d0; rw [st15] at d1; rw [st25] at d2
    obtain ⟨u0, u1⟩ := tL 5
    refine ⟨all3 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩, 1, Or.inl ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith

/-- **No regular heptagon in a three-fold symmetric equiangular hexagon** (lines 2085,
3336–3351): no regular heptagon in the plane has all of its vertices on the boundary of a
convex hexagon with three-fold rotational symmetry and all interior angles `120°`. -/
theorem no_heptagon_in_threefold_hexagon (H : ThreefoldHexagon) (Q : ℝ × ℝ) (R φ : ℝ)
    (hR : 0 < R) :
    ¬ ∀ j : ℤ, OnHexBoundary H.V (Q + R • dir2 (RegPoly.angle 7 j + φ)) := by
  intro hall
  obtain ⟨w, hw, l, hstrip⟩ := H.strips
  let θ := H.ψ - π / 2 - φ
  let l' : Fin 3 → ℝ := fun i => l i - dot2 (stripNormal H.ψ i) Q
  have key (j : ℤ) (i : Fin 3) :
      dot2 (stripNormal H.ψ i) (Q + R • dir2 (RegPoly.angle 7 j + φ)) =
        dot2 (stripNormal H.ψ i) Q +
          R * cos (RegPoly.angle 7 j - (θ + 2 * π * (i : ℕ) / 3)) := by
    have e : RegPoly.angle 7 j - (θ + 2 * π * (i : ℕ) / 3) =
        (RegPoly.angle 7 j + φ) - (H.ψ - π / 2 + 2 * π * (i : ℕ) / 3) := by
      simp only [θ]; ring
    rw [e, cos_sub]
    simp only [stripNormal, dot2, dir2, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  apply hept_not_threefold R w θ hR hw l'
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · obtain ⟨b1, b2⟩ := (hstrip _ (hall j)).1 i
    rw [key] at b1 b2
    simp only [l']
    constructor <;> linarith
  · obtain ⟨i, hi⟩ := (hstrip _ (hall j)).2
    refine ⟨i, ?_⟩
    rw [key] at hi
    simp only [l']
    rcases hi with h | h
    · left; linarith
    · right; linarith

end NgonsOnCube
