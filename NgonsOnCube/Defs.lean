import Mathlib

/-!
# The model: regular polygons inscribed in the unit cube

This file fixes every definition used by `NgonsOnCube/Statements.lean`.
To check *what* the project proves, a reader only needs to read this file and
`Statements.lean`. Everything else is proof, and Lean checks it.

## Modelling choices

* **Points.** A point of space is a triple `Fin 3 → ℝ`, and `p i` is its `i`-th coordinate.
  Mathlib's default metric on `Fin 3 → ℝ` is the *sup* metric, so Euclidean
  distance is defined explicitly below (`sqDist`, `eDist`). The project never uses
  Mathlib's `dist` on `Pt`.
* **Regular polygons.** A regular `n`-gon in space is the image of the standard regular
  `n`-gon in the plane, with vertices `(cos (2πj/n), sin (2πj/n))`, under a similarity
  `ℝ² → ℝ³`, `(u, v) ↦ c + u • a + v • b`, where `a ⊥ b` and `|a| = |b| = R > 0`.
  The paper uses the same description (appendix "A coordinate test for regularity",
  `NgonsOnCube.tex`, lines 2935–2945). Every planar regular `n`-gon in space arises this
  way, with any chosen vertex as vertex `0`. `R` is the circumradius and the side length
  is `2 R sin (π / n)` (proved as `RegPoly.eDist_vertex_succ`).
* **Inscribed** (paper, Sec. 2, line 162): every vertex lies on the surface of `[0,1]³`,
  and not all vertices lie on one face.
* **Side lengths.** Two regular `n`-gons with the same side length are congruent, so the
  paper's "possible sizes" are exactly the set `SideLengths n`.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-- Points of `ℝ³`, as coordinate triples. -/
abbrev Pt := Fin 3 → ℝ

/-- Euclidean inner product on `Pt`. -/
def dot (p q : Pt) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- Squared Euclidean distance. -/
def sqDist (p q : Pt) : ℝ := dot (p - q) (p - q)

/-- Euclidean distance. (Not Mathlib's `dist`, which on `Fin 3 → ℝ` is the sup metric.) -/
def eDist (p q : Pt) : ℝ := √(sqDist p q)

/-- The closed unit cube `[0,1]³`. -/
def InCube (p : Pt) : Prop := ∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ 1

/-- The six faces of the cube: coordinate `axis` equals `0` (`top = false`)
or `1` (`top = true`). -/
structure Face where
  axis : Fin 3
  top : Bool
  deriving DecidableEq, Fintype

/-- The value of the fixed coordinate on a face. -/
def Face.level (f : Face) : ℝ := if f.top then 1 else 0

/-- `p` lies on the (closed) face `f`. -/
def OnFace (f : Face) (p : Pt) : Prop := InCube p ∧ p f.axis = f.level

/-- `p` lies on the surface of the unit cube. -/
def OnSurface (p : Pt) : Prop := ∃ f : Face, OnFace f p

/-- A regular `n`-gon in space: centre `c`, orthogonal radius vectors `a`, `b`
of common length `R > 0`. The parameter `n` only enters through `vertex`. -/
structure RegPoly (n : ℕ) where
  c : Pt
  a : Pt
  b : Pt
  R : ℝ
  R_pos : 0 < R
  a_sq : dot a a = R ^ 2
  b_sq : dot b b = R ^ 2
  ab : dot a b = 0

namespace RegPoly

variable {n : ℕ}

/-- The angle of vertex `j` of the standard regular `n`-gon. -/
def angle (n : ℕ) (j : ℤ) : ℝ := 2 * π * j / n

/-- Vertex `j` (indices are integers; `vertex (j + n) = vertex j`). -/
def vertex (P : RegPoly n) (j : ℤ) : Pt :=
  P.c + Real.cos (angle n j) • P.a + Real.sin (angle n j) • P.b

/-- Side length of the polygon. -/
def side (P : RegPoly n) : ℝ := 2 * P.R * Real.sin (π / n)

end RegPoly

/-- `P` is non-trivially inscribed in the unit cube: every vertex is on the surface,
and no single face contains all vertices. -/
def Inscribed {n : ℕ} (P : RegPoly n) : Prop :=
  (∀ j : ℤ, OnSurface (P.vertex j)) ∧ ¬ ∃ f : Face, ∀ j : ℤ, OnFace f (P.vertex j)

/-- The set of side lengths of regular `n`-gons non-trivially inscribed in the unit cube. -/
def SideLengths (n : ℕ) : Set ℝ := {s | ∃ P : RegPoly n, Inscribed P ∧ P.side = s}

end NgonsOnCube
