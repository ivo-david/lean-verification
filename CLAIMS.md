# Claims ledger

This ledger records the main classifications and supporting results covered by the Lean verification, along with selected statements outside that scope. Line numbers refer to the paper version pinned in [SOURCE.md](SOURCE.md). Each row identifies the relevant Lean statements and their status where applicable.

**A row turns ✅ only after a fresh source rebuild (`python audit.py --negative-test`) succeeds and `AuditStrict.lean` enforces that project declarations depend on no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).** No row turns ✅ from reading the code alone.

The [verification report](audit/AUDIT.txt) summarizes the audited results. A proved side-length theorem does not certify every geometric argument used in the paper. In particular, the partial entries below distinguish geometric statements from their verified numerical consequences.

## Legend

| Mark | Meaning |
|---|---|
| ✅ | Proved in Lean. Checked by a fresh source rebuild with admissions fatal (`-E hasSorry`), `Audit.lean`, and `AuditStrict.lean`. |
| 🟨 | Partly proved. The note says which part is still open. |
| ⬜ | No direct Lean proof. The last column describes the scope. |
| 📚 | The paper cites this result instead of proving it. The Lean statement exists, but proving it is outside this project; anything that uses it lists it as an explicit hypothesis. |
| 💬 | Narrative or heuristic text, not a claim to formalize (for example, "by the intermediate value theorem we can hope…"). Where it supports a formal claim, that claim is formalized directly instead. |

`Claim.X` names refer to [NgonsOnCube/Statements.lean](NgonsOnCube/Statements.lean). Other names are lemmas in the proof files.

## Verification status

All 30 named `Claim.*` propositions have unconditional proofs. The [verification report](audit/AUDIT.txt) gives the build results, proof dependencies, and rejection tests.

---

## Table 1 (line 103)

| ID | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|
| T3 | n=3: side lengths (0, √2] | `Claim.table3` → `table3` (Triangle.lean) | ✅ | `triangleBound` + diagonal sections x+y+z=k |
| T4 | n=4: (0, 3√2/4] | `Claim.table4` → `table4` (SquareBound.lean) | ✅ | Direct proof of the sharp bound for equal orthogonal box-constrained vectors, plus the square family. No cited bound is assumed. |
| T5 | n=5: (0, s_max] | `Claim.table5` → `table5` (PentagonFinal.lean); `pentagon_all_sizes` (PentagonBound.lean) | ✅ | Both pentagon families give every side in (0, s_max]; the upper bound is `pentagon_bound_of_width` applied to the proved `decagonWidth`. |
| T6 | n=6: (0, √2/2] | `Claim.table6` → `table6` (Hexagon.lean) | ✅ | hexagon family + `hexagon_bound` |
| T7 | n=7: exactly three values | `Claim.table7` → `table7`, `Claim.table7_distinct` → `table7_distinct` (HeptagonClass.lean) | ✅ | `heptagons` |
| T8 | n=8: exactly two values | `Claim.table8` → `table8`, `Claim.table8_distinct` → `table8_distinct` (OctagonClass.lean, Octagon.lean) | ✅ | `octagons` |
| T9 | n=9: exactly one value | `Claim.table9` → `table9` (Nonagon.lean) | ✅ | `nonagon` |
| T10 | n=10: none | `Claim.table10` → `table10` (DecagonFinal.lean) | ✅ | Opposite-edge contact patterns, exact frame algebra, and exhaustive index cases. No cited exclusion theorem is assumed. |
| T11 | n=11: none | `Claim.table11` → `table11` (Contact.lean) | ✅ | `undecagon` |
| T12 | n=12: exactly one value | `Claim.table12` → `table12` (Dodecagon.lean) | ✅ | explicit dodecagon + `dodecagonUnique` |

## Introduction and preliminaries

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| I1 | 70 | At most two vertices per face, so n ≤ 12 | `Claim.atMostTwelve` → `atMostTwelve`; `card_face_le_two` (Contact.lean) | ✅ | contact lemma K1 + pigeonhole `card_le_sum_faces` |
| I2 | 78–83 | Inscribable iff 3 ≤ n ≤ 9 or n = 12 | `inscribable_iff` (Existence.lean), with explicit premise `3 ≤ n` | ✅ | All required constructions and exclusions are proved; no pentagon upper bound is needed. |
| I3 | 160 | Apothem r = R cos(π/n); side midpoints form a regular n-gon of circumradius r | `midpoints_regular`, `eDist_center` (Misc.lean) | ✅ | Constructs the polygon, proves its radius and centre, and identifies every vertex with a side midpoint. |
| I4 | — | Side length of `RegPoly` is the Euclidean distance between consecutive vertices | `RegPoly.eDist_vertex_succ` (Basic.lean) | ✅ | justifies the model (Defs.lean) |

## Sec. 3 Cube cross-sections

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| X1 | 172 | The whole section x+y+z=k, 0<k≤1, is an equilateral triangle of side k√2 | `triangle_whole_section` (Misc.lean), `triangleSection_side` (Triangle.lean) | ✅ | Identifies the entire section with the convex hull of its three vertices. |
| X2 | 174 | The whole section x+y+z=3/2 is a regular hexagon of side √2/2 | `hexagon_whole_section` (Misc.lean), `hexagonSection_side` (Hexagon.lean) | ✅ | Identifies the entire section with the convex hull of the six cube-edge midpoints. |
| X3 | 277 | No regular cross-section with 5 or ≥7 sides | `regular_section_side_count` (Misc.lean) | ✅ | Every side belongs to a distinct varying cube face. Parallel edge constraints exclude five sides. |
| X4 | 281–288 | Regular sections are triangles (0,√2], squares of side 1, hexagons of side √2/2 | `regular_section_classification` (Misc.lean) | ✅ | The classification is an iff for convex hulls equal to whole plane sections. |
| X5 | 292 | Thm `thm:triangle`: an inscribed equilateral triangle has side ≤ √2 | `Claim.triangleBound` → `triangleBound` (Triangle.lean) | ✅ | the three projected 2×2 determinants are (3√3/2)·(minors of a, b); Lagrange's identity gives Σ minors² = R⁴ |
| X6 | 302 | A triangle in the unit square has area ≤ ½ | `det_le_one_of_unit_square` (Triangle.lean) | ✅ | `nlinarith` with products of the box constraints |

## Sec. 4 Doubling

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| D1 | 330–332 | Doubling places alternate edges on the original sides and gives the side formula | `exists_doubling`, `doubling_side` (Misc.lean) | ✅ | The construction has the same centre and apothem. Both endpoints of each alternate edge lie in the original open side segment. |
| D2 | 351 | Sizes obtained by geometrically doubling whole regular cross-sections | `doubling_section_classification`, `doubled_section_surface` (Misc.lean) | ✅ | The exact image of the operation is proved, and every doubled vertex lies on the cube surface. |
| D3 | 372 | The dodecagon is unique | `Claim.dodecagonUnique` → `dodecagonUnique` (Dodecagon.lean) | ✅ | every face holds exactly two vertices, so 2Mᵢcos(π/12) = 1 (`amp_of_two_two`), and Σ Mᵢ² = 2R². This does not need the uniqueness of the hexagonal cross-section |

## Sec. 5 Odd number of sides

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| K1 | (402) | Vertices on face xᵢ=0: at most two, and two are adjacent (similarly for xᵢ=1) | `coord_sinusoid`, `near_of_max`, `near_of_mem_top`/`_bot`, `card_face_le_two` (Contact.lean) | ✅ | coordinate i is c + M cos(2π(j−z)/n); maximisers lie within ½ step of z |
| K2 | 394 | Lemma `lem:odd`, part 1: at most 3 vertices on a pair of opposite faces (n odd) | `odd_pair_card_le_three` (Contact.lean) | ✅ | a pair on one face forces z to a half-integer, so the opposite face has ≤ 1 vertex |
| K3 | 398 | Lemma `lem:odd`, part 2: indexed edge/opposite-vertex pattern for every odd n | `odd_axis_edge_vertex` (OddContact.lean) | ✅ | For every n=2m+1≥3 and every axis with three contacts, gives k, the face level, the adjacent edge k,k+1, and opposite vertex k+m+1. |
| K4 | 411 | Corollary: no undecagon | `Claim.undecagon` → `undecagon` (Contact.lean) | ✅ | `odd_le_nine`: pigeonhole + K2 |
| K5 | 423 | Universal nonagon face pattern (2,1,2,1,2,1) | `nonagon_face_pattern`, `nonagon_unique_face` (OddContact.lean) | ✅ | Each face has its exact cyclic contact indices. Each vertex belongs to exactly one cube face. |
| K6 | 494 | Heptagon assigned-axis counts (3,3,1) or (3,2,2) | `heptagon_assigned_axis_counts` (OddContact.lean) | ✅ | Counts the assigned vertices under any choice of one incident face per vertex. |
| K7 | 496 | Cyclic heptagon face counts | `heptagon_face_pattern` (OddContact.lean) | ✅ | The cyclic assignment word has runs of lengths (1,2,2,2), (1,1,1,2,2), or (1,1,1,1,1,2). |

## Sec. 6 Inscribing polygons in a triangle (+ appendices A1, A2)

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| S1 | 845 | The apex angle of the square’s enclosing triangle is arccos(4/5) ≈ 36.87° | `square_triangle_apex`, `square_triangle_angle_rounding` (Misc.lean) | ✅ | Uses the actual triangle coordinates and a strict rounding interval in degrees. |
| S2 | 847 | Regular pentagon in a 36°–72°–72° triangle | `pentagon_triangle` (Misc.lean) | ✅ | Checks all vertices, two wall edge contacts, the base contact, and the angles. |
| S3 | 851 | Representative sections of the square family: triangle, quadrilateral, hexagon; the largest square passes through the centre | `square_family_sections` (SectionInstances.lean) | ✅ | The whole section of `squarePoly t` is `2x+y−2z = 5t/2−2`. Its extreme points are exactly 3 for t ≤ 2/5, 4 for 2/5 < t ≤ 4/5 and 6 for 4/5 < t ≤ 1. |
| S3p | 984 | Representative sections of the parallel pentagon family: triangle, then trapezoid; the largest pentagon lies in a trapezoid | `pentagon_family_sections` (SectionInstances.lean) | ✅ | The whole section of `pentParPoly t` is `qx+y+z = 2tq`. It has 3 extreme points for t ≤ 1/2 and 4 for 1/2 < t ≤ 1, with one pair of parallel sides and one non-parallel pair. |
| A1 | 2893–2907 | Q₁..Q₄ form a square of side 3√2/4 centred at (½,½,½); the homothety from Z gives every side in (0, 3√2/4] | `Claim.squareFamily` → `squareFamily` (Square.lean) | ✅ | `squarePoly t`: vertices Z + t(Qₖ − Z) |
| S4 | 971 | Thm `thm:largestsquare` | `Claim.largestSquare` → `largestSquare` (SquareBound.lean) | ✅ | Direct algebraic upper bound and an attaining square. |
| S5 | 976–982 | Prince Rupert passage | — | ⬜ | The passage problem is outside the Lean square proof. For passage by translation with strict clearance, 3√2/4 is the supremum. The converse from passages to square fitting follows from [Bezdek, Guan, Hujter and Joós, Theorem 2](https://arxiv.org/html/2111.03817). |
| A2 | 2909–2930 | Explicit regular pentagon of side √(2√5−4) in x+q(y+z)=2; homothety from the origin | `Claim.parallelPentagonFamily` → `parallelPentagonFamily` (Pentagon.lean) | ✅ | `pentParPoly t`: centroid + cos/sin frame; 1/q = √(√5−2) (`pIq_eq`) |
| S6 | 1133 | Hexagon family (0, √2/2]: permutations of (2r, r, 0) | `Claim.hexagonFamily` → `hexagonFamily` (Hexagon.lean) | ✅ | explicit `hexagonSection r` |
| S7 | 1266 | Thm `thm:largesthexagon` | `Claim.largestHexagon` → `largestHexagon` (Hexagon.lean) | ✅ | opposite vertices give \|2⟨mᵢ,w⟩\| ≤ 1 in 3 directions, so aᵢ²+bᵢ² ≤ ⅓ (`hex_coord_bound`), and 2R² ≤ 1 |

## Sec. 7 Triangle inscription, almost (+ A4 cases I, II)

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| H1 | 1471 | Triangle apex angles 180°/7 and 540°/7 | `hept4_corner_triangle`, `hept5_corner_triangle` (SectionInstances.lean) | ✅ | Each heptagon plane cuts the nonnegative octant in the convex hull of its three axis intercepts. The triangle contains every heptagon vertex, its two legs at the apex are equal, and the apex angle is exactly π/7, respectively 3π/7. |
| H2 | 1474, 2994–3023 | Case I heptagon, side √(2/cos(π/7) − 2) | `hept4_mem` (Heptagon.lean) | ✅ | `sinPoly` with x, y, z = cᵢ − Mᵢcos(2π(j − zᵢ)/7); tight-frame identities by product-to-sum |
| H3 | 1478, 3025–3067 | Case II heptagon, side 2 sin(π/7)√(1+cos 3π/7)/(1+cos π/7) | `hept5_mem` (Heptagon.lean) | ✅ | same; y ≤ √(2b) < 1 since cos(3π/7) < ½ |
| W1 | 532, 3015–3022 | The whole section of the case I heptagon is a quadrilateral, in the plane x+y+Bz = A with 0 < A−B < A < 1 | `hept4_whole_section` (SectionInstances.lean) | ✅ | `hept4Poly.wholeSection` equals that plane section. Its extreme points are four listed distinct points, so their `ncard` is 4. |
| W2 | 532, 3054–3067 | The whole section of the case II heptagon is a pentagon, in the plane γ(x+z)+y = η with γ < η < 2γ and η < 1 | `hept5_whole_section`, `heptG5_eq` (SectionInstances.lean) | ✅ | Exactly five extreme points. `heptG5_eq` identifies γ with the paper's √(b/(1−b)). |
| W3 | 532, 3120–3122 | The whole section of the case III heptagon is a hexagon | `hept6_whole_section` (SectionInstances.lean) | ✅ | The plane is x−y+mz = e with 0 < e < m < 1. Exactly six extreme points, two on each pair of opposite faces. |
| N1 | 1589 | The nonagon section is a three-fold symmetric equiangular hexagon | `nonagon_diagonal_section`, `diagonal_hexagon_geometry` (Misc.lean) | ✅ | Permutations and reflections give a diagonal cut with level between 1 and 2. The whole section has six listed corners, cyclic coordinate symmetry and interior angle cosine −1/2. |
| N2 | 1639 | IVT existence of the nonagon; the alternating side ratio of the diagonal hexagons runs over (0, 1] | `nonagonPoly`, `nonagonPoly_inscribed` (Nonagon.lean), `diagonal_hexagon_ratio` (SectionInstances.lean) | ✅ | Existence by an explicit polygon with contacts {0,1,5}, {3,4,8}, {6,7,2}. The diagonal section x+y+z = 1+t has alternating sides √2(1−t) and √2t. The ratio t/(1−t) is continuous and strictly increasing on [0, ½] from 0 to 1, and each ratio in (0, 1] occurs for exactly one t. |
| N3 | 1714 | Thm `thm:nonagonsizes` (iff) | `Claim.nonagon` → `nonagon` (Nonagon.lean) | ✅ | each pair holds 3 vertices, so Mᵢ(1+cos π/9) = 1 (`amp_of_odd_three`); Σ Mᵢ² = 2R²; half-angle identity |

## Sec. 8 Tilted pentagon family (+ A5, A6)

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| P1 | 1838–1840, 3164 | s₀ = 1/(φ cos 9°) = √2 r₀ | `tpR0_eq` (TiltedPentagon.lean) | ✅ | √(3−φ) = (√5−1)cos(π/10), then a polynomial identity in cos(π/10) |
| A5a | 3137–3157 | Vertices A..E with z² = φ²(−φr² + 2φ²r − 2) form a regular pentagon | `tpPoly`, `tp_base`, `tpPoly_side` (TiltedPentagon.lean) | ✅ | centroid + frame with B̂ ∥ (1,−1,0); side √2 r via \|AB\|² = 2r² |
| A5b | 3159–3169 | r₀, r_max; the family realizes (s₀, s_max] | `Claim.tiltedPentagonFamily` → `tiltedPentagonFamily`, `tpRmax_eq`, `tpG_pos`, `tpG_le_one` | ✅ | z² = φ³(3 − φ − (φ − r)²) ∈ (0, 1] on (r₀, r_max] |
| A5c | 1846, 3171–3180 | Unique ceiling-corner contact; the section is a pentagon before it, a pentagon at it, and a hexagon after it | `tilted_pentagon_plane`, `tilted_pentagon_corner_iff`, `tilted_pentagon_corner_unique`, `tilted_pentagon_corner_section` (Misc.lean), `tilted_pentagon_section_shapes` (SectionInstances.lean) | ✅ | The whole section of `tpPoly r` is x+y+kz = h. For r₀ < r < r_c it has exactly five extreme points (h < k). At r_c it has five, one at (0,0,1). For r_c < r ≤ r_max it has exactly six (0 < h−k < 1). |
| P2 | 2033, 3189–3330 | Lemma `lem:decagonwidth` | `Claim.decagonWidth` → `decagonWidth` (WidthMain.lean) | ✅ | The appendix proof, step by step. Minimizing frame by compactness (`exists_min_frame`); sign normalization of the normal (`flip`, `mval_flip`); row bound `nᵢ² > k₀²` (`row_small`); tied maxima (`tie_bound`, lines 3219–3245); unique maxima and cyclic gaps 108°, 108°, 144° (`dval_lt_of_ne`, `gap`, `gap_pattern`, lines 3247–3268); stationarity: otherwise an explicit Cayley rotation lowers every maximum (`descent`, `cayley_dot`), else the Cramer identity gives the weights (`cramer_cyc`, `mu_id`) with positive signs (`gap_orient`); `M pᵢ = λᵢ uᵢ` and symmetry (`S_rows`); determinant and trace positivity (`psd_of_tr_det`); trace comparison with the extremal orientation (`compare_core`, `compare_pattern`, lines 3290–3330). The constants satisfy `w₀² + k₀² = 1` (`k0_sq_add_w0_sq`). |
| P2s | 3332–3334 | The bound is attained by the explicit orientation A, B | `Claim.decagonWidthSharp` → `decagonWidthSharp` (PentagonFinal.lean) | ✅ | A, B orthonormal; all 30 decagon coordinates have absolute value ≤ τ (`dec_bounds`, `abs_opt`), and equality is attained (lower bound from `width_ge`). |
| P3 | 2040 | √2/(3+√5−2√3) = (6√2−√6+4√10+3√30)/44 | `tau_eq` (Constants.lean) | ✅ | cross-multiply; certificate in √3, √5 |
| P4 | 2045 | Thm `thm:pentagonsizes` | `Claim.largestPentagon` → `largestPentagon` (PentagonFinal.lean) | ✅ | The endpoint occurs (`pentagon_max_mem`); maximality is the diagonal projection argument `pentagon_bound_of_width` applied to `decagonWidth`. `AuditStrict.lean` restates it with the radical (√2+√6+√10−√30)/2. |
| P5 | 2026 | s₀ < √(2√5−4), so the families overlap | `Claim.pentagonFamiliesOverlap` → `pentagonFamiliesOverlap` (Constants.lean) | ✅ | cos(π/20) ≥ 1 − (π/20)²/2 > 0.98 and π < 3.15 |
| P6 | 2074 | (3+√5−2√3)/(√2φ) = (1+√3+√5−√15)/√2 = s_max, and s_max = 1/(φτ) | `sPentMax_eq`, `sPentMax_eq_bound` (Constants.lean) | ✅ | algebra |

## Sec. 9 The last heptagon (+ A4 case III, A7)

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| H4 | 2085, 3336–3351 | No heptagon in a three-fold symmetric equiangular hexagon | `hept_not_threefold` (Misc.lean), `ThreefoldHexagon.strips`, `no_heptagon_in_threefold_hexagon` (HexagonStrips.lean) | ✅ | `ThreefoldHexagon` is a convex hexagon whose sides turn by 60° (all interior angles 120°) and which a rotation by 120° maps to itself. `strips` derives three strips of one common positive width with normals spaced by 120°. `no_heptagon_in_threefold_hexagon` then excludes a regular heptagon with all vertices on the hexagon boundary, through `hept_not_threefold`. |
| H5 | 2270–2280, 3069–3132 | Case III heptagon: side 2√2·b·sin(π/7), b the smaller root of the quadratic | `hept6_mem` (Heptagon6.lean), `caseIII_alg` (HeptagonClass.lean) | ✅ | existence by interval bounds; uniqueness: `lem:app-symmetry`, then H > 0 and v > 0 from the supporting lines, and the larger root would give v < 0 |
| H5a | 2276, 3093–3110 | Case III height function, its strict decrease and endpoint comparisons | — | ⬜ | Lean proves existence and the admissible side length via the quadratic argument in H5. The height-function argument is outside the verification. |
| H6 | 2421 | Thm `thm:heptagon-classification` | `Claim.heptagons` → `heptagons` (HeptagonClass.lean) | ✅ | normalise an axis with an edge and its opposite vertex (`hept_full_axis`, `RegPoly.shift`); in the paper's frame (`hept_paper`) cases I/II/III give R² = 1/(2c(1+c)), d²(1+cos 3α), 2b² (`caseI_alg`, `caseII_alg`, `caseIII_alg`) |
| A3 | 2948–2964 | Lemma `lem:app-symmetry` | `app_symmetry` (HeptagonClass.lean) | ✅ | as in the paper, including the degenerate case B = D = 0 |

## Sec. 10 Octagons (+ A8)

| ID | Line | Claim | Lean | Status | Proof notes |
|---|---|---|---|---|---|
| O1 | 3360–3363 | Every even n: at most two contacts, or four on opposite edges, per axis | `even_axis_opposite_edges`, `even_pair_card` (ContactPatterns.lean) | ✅ | Universal statement for n=2m≥4 and every axis. Both the cardinality alternative and indexed opposite edges are proved. |
| O2 | 2448, 3371–3383 | Four-face octagon size and the whole unit-square section | `frame_E` (OctagonCore.lean), `octagon_whole_section_shape` (OctagonClass.lean) | ✅ | The radius calculation supplies the size. The whole-section theorem identifies the unit square in the case where a cube face has no vertex contact. |
| O3 | 2450 | No pentagonal whole section of an inscribed octagon | `octagon_no_pentagonal_section` (OctagonClass.lean) | ✅ | Central reflection pairs every extreme point of the section with a distinct extreme point. |
| O4 | 2513 | The six-face octagon is centred at the cube centre | `ax_37`, `ax_26` (OctagonCore.lean) | ✅ | an axis holding two opposite vertices has c = ½; this answers the margin note at line 2513 |
| O5 | 3385–3409 | Six-face case gives R = cos(π/8) + 1/√2 − 1 | `frame_B2` (OctagonCore.lean) | ✅ | the frame equations factor as (p + √2q + ½)(p − √2q − 3/2) = 0; this replaces Lemma `lem:app-symmetry` for the octagon |
| O6 | 2665, 2678 | 2 sin(π/8)(cos(π/8)+√2/2−1) = (√2+√(2+√2)−3√(2−√2))/2 | `sOct6_eq_text`, `oct6Poly_side` (Octagon.lean) | ✅ | cos(π/8) = (√2+1) sin(π/8) reduces everything to sin²(π/8) = (2−√2)/4 |
| O7 | 3422–3433 | Tilted octagon plane, floor and ceiling contacts, wall equation, and angle ≈ 30.94° | `oct_tilt`, `octagon_tilt_geometry`, `octagon_tilt_angle` (Misc.lean) | ✅ | The frame gives the stated radius and cutting plane. The wall expression characterizes containment and equality gives all four vertical wall contacts. |
| O7r | 2661 | At the tilt through a main diagonal the section is a rhombus with diagonals √3 and √2, and all eight octagon vertices are outside the cube | `octagon_tilt_rhombus` (SectionInstances.lean) | ✅ | At k = 1 the whole section of `octTiltPoly 1` is x−y+2z = 1. It contains the main diagonal from (1,0,0) to (0,1,1) and has exactly four extreme points, with equal sides √5/2 and diagonals √3, √2. No vertex of the octagon lies in the cube. |
| O8 | 2673 | Octagon theorem | `Claim.octagons` → `octagons` (OctagonClass.lean) | ✅ | full axis (O1), re-indexing (`RegPoly.shift`), explicit coordinates, `oct_core`; both values occur (`oct4_mem`, `oct6_mem`) |

## Decimal approximations

| ID | Claim | Lean | Status |
|---|---|---|---|
| Z1 | Rounding of the displayed exact side lengths, diagonal-width constant, corner parameters and tilt angle | `displayed_side_rounding`, `corner_parameter_rounding`, `octagon_tilt_angle`, `square_triangle_angle_rounding` (Misc.lean) | ✅ Strict rational half-unit bounds certify the displayed precision. |

## Results cited by the paper

| Result | Where used | How it enters Lean |
|---|---|---|
| Nieuwland / Jerrard–Wetzel square bound | T4, S4 | Now proved directly in SquareBound.lean. |
| Ionaşcu–Ionin: no decagon | T10 | Now proved directly in Decagon.lean, DecagonClass.lean, and DecagonFinal.lean. |
| Dilworth–Mane | 2085, 2515 (motivation only) | not needed |
| Borovik–Gardiner | 279 (motivation only) | not needed |
