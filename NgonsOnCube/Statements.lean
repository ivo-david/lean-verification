import NgonsOnCube.Defs

/-!
# The paper's results, stated formally

Every main result of *How Many Different Regular n-gons Can Be Inscribed in a Cube?*
(`n-gons on cube/NgonsOnCube.tex`, version pinned in `SOURCE.md`) is a `Prop` here.
Constants are written in the paper's own form, so they can be compared with the PDF
by eye. Alternative closed forms are proved equal in `NgonsOnCube/Constants.lean`.

This file contains **statements only, with no proofs**. Each `Claim.*` is proved (or not)
by a theorem of the same name in lower case, in the file listed in `CLAIMS.md`.
`Audit.lean` prints the axioms behind each proved claim, so any use of `sorry`
shows up there.

Line numbers refer to the pinned version of the `.tex` file.
-/

noncomputable section

open Real

namespace NgonsOnCube

/-! ## Constants, exactly as printed in the paper -/

/-- Golden ratio `φ = (1 + √5)/2`, written `phi` (line 1842). -/
def phi : ℝ := (1 + √5) / 2

/-- First heptagon, four-face section (lines 1474, 2426). -/
def sHept4 : ℝ := √(2 / cos (π / 7) - 2)

/-- Second heptagon, five-face section (lines 1478, 2428). -/
def sHept5 : ℝ := 2 * sin (π / 7) * √(1 + cos (3 * π / 7)) / (1 + cos (π / 7))

/-- The root called `b` in Theorem `thm:heptagon-classification` (lines 2434–2437),
with `α = π/7` and `c = cos α`. -/
def heptRoot : ℝ :=
  (cos (π / 7) * cos (π / 14)
      - √(cos (π / 7) ^ 2 * cos (π / 14) ^ 2
            - 1 / 2 * (1 + cos (π / 7)) * cos (2 * π / 7) * (2 - cos (π / 7))))
    / ((1 + cos (π / 7)) * cos (2 * π / 7))

/-- Third heptagon, six-face section: `2√2 b sin α` (line 2431). -/
def sHept6 : ℝ := 2 * √2 * heptRoot * sin (π / 7)

/-- Doubled-square octagon (lines 361, 2677). -/
def sOct4 : ℝ := √2 - 1

/-- Tilted octagon, as in the theorem of Sec. 10 (line 2678). -/
def sOct6 : ℝ := (√2 + √(2 + √2) - 3 * √(2 - √2)) / 2

/-- Nonagon (Theorem `thm:nonagonsizes`, line 1719). -/
def sNon : ℝ := √6 * tan (π / 18)

/-- Dodecagon (lines 365, 376). -/
def sDodec : ℝ := (2 * √6 - 3 * √2) / 2

/-- Largest parallel-family pentagon (line 986). -/
def sPentPar : ℝ := √(2 * √5 - 4)

/-- Flat starting position of the tilted pentagon family, `1/(φ cos 9°)` (line 1840). -/
def sPent0 : ℝ := 1 / (phi * cos (π / 20))

/-- Largest pentagon (Theorem `thm:pentagonsizes`, line 2047). -/
def sPentMax : ℝ := (√2 + √6 + √10 - √30) / 2

/-- Constant `τ` of the diagonal-width lemma (line 2040), written `tau`. -/
def tau : ℝ := √2 / (3 + √5 - 2 * √3)

/-! ## Table 1 (line 103) -/

def Claim.table3 : Prop := SideLengths 3 = Set.Ioc 0 √2
def Claim.table4 : Prop := SideLengths 4 = Set.Ioc 0 (3 * √2 / 4)
def Claim.table5 : Prop := SideLengths 5 = Set.Ioc 0 sPentMax
def Claim.table6 : Prop := SideLengths 6 = Set.Ioc 0 (√2 / 2)
def Claim.table7 : Prop := SideLengths 7 = {sHept4, sHept5, sHept6}
def Claim.table8 : Prop := SideLengths 8 = {sOct4, sOct6}
def Claim.table9 : Prop := SideLengths 9 = {sNon}
/-- Cited from Ionaşcu–Ionin; the paper gives no proof (line 85). -/
def Claim.table10 : Prop := SideLengths 10 = ∅
def Claim.table11 : Prop := SideLengths 11 = ∅
def Claim.table12 : Prop := SideLengths 12 = {sDodec}

/-- The counts in Table 1 for `n = 7, 8`: the listed values are pairwise distinct. -/
def Claim.table7_distinct : Prop :=
  sHept4 ≠ sHept5 ∧ sHept4 ≠ sHept6 ∧ sHept5 ≠ sHept6
def Claim.table8_distinct : Prop := sOct4 ≠ sOct6

/-- Folklore puzzle (line 70): at most two vertices per face, hence `n ≤ 12`. -/
def Claim.atMostTwelve : Prop := ∀ n : ℕ, 3 ≤ n → (SideLengths n).Nonempty → n ≤ 12

/-! ## Results in the body of the paper -/

/-- Theorem `thm:triangle` (line 292). -/
def Claim.triangleBound : Prop := ∀ s ∈ SideLengths 3, s ≤ √2

/-- Proposition `prop:crosssections` (line 351): the doubling procedure. -/
def Claim.doubling : Prop :=
  Set.Ioc 0 (√2 / 3) ⊆ SideLengths 6 ∧ sOct4 ∈ SideLengths 8 ∧ sDodec ∈ SideLengths 12

/-- Dodecagon uniqueness (proposition at line 372). -/
def Claim.dodecagonUnique : Prop := SideLengths 12 ⊆ {sDodec}

/-- Corollary at line 411. -/
def Claim.undecagon : Prop := SideLengths 11 = ∅

/-- Parallel square family (line 851, appendix `app:parallel-square`). -/
def Claim.squareFamily : Prop := Set.Ioc 0 (3 * √2 / 4) ⊆ SideLengths 4

/-- Theorem `thm:largestsquare` (line 971). The paper cites Nieuwland / Jerrard–Wetzel
for the upper bound. -/
def Claim.largestSquare : Prop := IsGreatest (SideLengths 4) (3 * √2 / 4)

/-- Parallel pentagon family (line 984, appendix `app:parallel-pentagon`). -/
def Claim.parallelPentagonFamily : Prop := Set.Ioc 0 sPentPar ⊆ SideLengths 5

/-- Parallel hexagon family (line 1133). -/
def Claim.hexagonFamily : Prop := Set.Ioc 0 (√2 / 2) ⊆ SideLengths 6

/-- Theorem `thm:largesthexagon` (line 1266). -/
def Claim.largestHexagon : Prop := IsGreatest (SideLengths 6) (√2 / 2)

/-- Theorem `thm:nonagonsizes` (line 1714). -/
def Claim.nonagon : Prop := SideLengths 9 = {sNon}

/-- Tilted pentagon family (Sec. 8 and appendix `app:tilted-pentagon`, line 2024). -/
def Claim.tiltedPentagonFamily : Prop := Set.Ioc sPent0 sPentMax ⊆ SideLengths 5

/-- The two pentagon families overlap (line 2026). -/
def Claim.pentagonFamiliesOverlap : Prop := sPent0 < sPentPar

/-- Lemma `lem:decagonwidth` (line 2033), with the basis fixed to the standard one
(equivalent to the paper's version by rotating the plane instead of the basis).
The five unit vectors `cos (jπ/5) u + sin (jπ/5) v` have unoriented directions
spaced by `36°`. -/
def Claim.decagonWidth : Prop :=
  ∀ u v : Pt, dot u u = 1 → dot v v = 1 → dot u v = 0 →
    ∃ i : Fin 3, ∃ j : Fin 5, tau ≤ |(cos (j * π / 5) • u + sin (j * π / 5) • v) i|

/-- Sharpness of Lemma `lem:decagonwidth` (lines 3332–3334). With `w₀ = τ / cos 18°` and
`k₀ = (√2 τ − cos 36°)/sin 36°` (lines 3195–3196), the vectors `A = (−e₁ + e₂)/√2` and
`B = −k₀ (e₁ + e₂)/√2 + w₀ e₃` (line 3311) are orthonormal, and the largest absolute
coordinate of the ten decagon vectors `A cos (jπ/5) + B sin (jπ/5)`, `0 ≤ j < 10`, is `τ`. -/
def Claim.decagonWidthSharp : Prop :=
  let w₀ := tau / cos (π / 10)
  let k₀ := (√2 * tau - cos (π / 5)) / sin (π / 5)
  let A : Pt := ![-1 / √2, 1 / √2, 0]
  let B : Pt := ![-k₀ / √2, -k₀ / √2, w₀]
  dot A A = 1 ∧ dot B B = 1 ∧ dot A B = 0 ∧
    IsGreatest {x | ∃ (i : Fin 3) (j : Fin 10),
      x = |(cos ((j : ℕ) * π / 5) • A + sin ((j : ℕ) * π / 5) • B) i|} tau

/-- Theorem `thm:pentagonsizes` (line 2045). -/
def Claim.largestPentagon : Prop := IsGreatest (SideLengths 5) sPentMax

/-- Theorem `thm:heptagon-classification` (line 2421). -/
def Claim.heptagons : Prop := SideLengths 7 = {sHept4, sHept5, sHept6}

/-- Theorem in Sec. 10 (line 2673). -/
def Claim.octagons : Prop := SideLengths 8 = {sOct4, sOct6}

end NgonsOnCube
