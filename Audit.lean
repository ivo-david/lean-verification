import NgonsOnCube

/-!
# Audit

Run with `lake env lean Audit.lean` after `lake build`.

For each proved claim, Lean prints the axioms it depends on. A trustworthy proof
lists only `propext`, `Classical.choice` and `Quot.sound`. If `sorryAx` appears,
the proof is incomplete. A claim that appears here must have status ✅ in CLAIMS.md.

Each `example` restates a `Claim.*` from `Statements.lean`, so the check also confirms
that the named theorem proves exactly that statement.
-/

open NgonsOnCube

-- Table 1
example : Claim.table4 := table4
example : Claim.largestSquare := largestSquare
example : Claim.table10 := table10
#print axioms table4
#print axioms largestSquare
#print axioms table10
example : Claim.table3 := table3
example : Claim.table6 := table6
example : Claim.table9 := table9
example : Claim.table11 := table11
example : Claim.table12 := table12
#print axioms table3
#print axioms table6
#print axioms table9
#print axioms table11
#print axioms table12
example : Claim.table8 := table8
example : Claim.octagons := octagons
#print axioms table8
example : Claim.table7 := table7
example : Claim.heptagons := heptagons
example : Claim.table7_distinct := table7_distinct
#print axioms table7
#print axioms table7_distinct
#print axioms app_symmetry

-- Results in the body of the paper
example : Claim.atMostTwelve := atMostTwelve
example : Claim.triangleBound := triangleBound
example : Claim.hexagonFamily := hexagonFamily
example : Claim.largestHexagon := largestHexagon
example : Claim.nonagon := nonagon
example : Claim.undecagon := undecagon
example : Claim.dodecagonUnique := dodecagonUnique
#print axioms atMostTwelve
#print axioms triangleBound
#print axioms hexagonFamily
#print axioms largestHexagon
#print axioms nonagon
#print axioms undecagon
#print axioms dodecagonUnique
example : Claim.squareFamily := squareFamily
example : Claim.doubling := doubling
example : Claim.table8_distinct := table8_distinct
example : Claim.pentagonFamiliesOverlap := pentagonFamiliesOverlap
#print axioms squareFamily
#print axioms doubling
#print axioms table8_distinct
#print axioms pentagonFamiliesOverlap

-- Constructions and closed forms
#print axioms oct4_mem
#print axioms oct6_mem
#print axioms sOct6_eq_text
#print axioms tau_eq
#print axioms sPentMax_eq
#print axioms sPentMax_eq_bound

-- Pentagon families and heptagon constructions
example : Claim.parallelPentagonFamily := parallelPentagonFamily
example : Claim.tiltedPentagonFamily := tiltedPentagonFamily
#print axioms parallelPentagonFamily
#print axioms tiltedPentagonFamily
#print axioms tpR0_eq
#print axioms tpRmax_eq
#print axioms hept4_mem
#print axioms hept5_mem
#print axioms hept6_mem
#print axioms heptRoot_quadratic

-- Key lemmas
#print axioms odd_pair_card_le_three
#print axioms card_face_le_two
#print axioms RegPoly.eDist_vertex_succ

-- Completion work: generic contact patterns, repaired lemmas, and existence.
#print axioms odd_axis_edge_vertex
#print axioms even_axis_opposite_edges
#print axioms even_pair_card
#print axioms inscribable_iff
#print axioms midpoints_regular
#print axioms doubling_side
#print axioms cornerContact
#print axioms oct_tilt
example : Set.Ioc 0 sPentMax ⊆ SideLengths 5 := pentagon_all_sizes
example : sPentMax ∈ SideLengths 5 := pentagon_max_mem

-- The diagonal-width lemma and the pentagon classification (proved unconditionally).
example : Claim.decagonWidth := decagonWidth
example : Claim.table5 := table5
example : Claim.largestPentagon := largestPentagon
example : Claim.decagonWidthSharp := decagonWidthSharp
#print axioms decagonWidth
#print axioms table5
#print axioms largestPentagon
#print axioms decagonWidthSharp
#print axioms Width.width_ge
#print axioms Width.width_core
#print axioms Width.descent
#print axioms Width.tie_bound
#print axioms Width.gap
#print axioms Width.compare_core
#print axioms Width.compare_pattern
#print axioms Width.k0_sq_add_w0_sq
-- The earlier conditional forms remain available.
example : Claim.decagonWidth → Claim.table5 := table5_of_width
example : Claim.decagonWidth → Claim.largestPentagon := largestPentagon_of_width

-- Whole-section geometry, contact patterns, and displayed numerical values.
#print axioms triangle_whole_section
#print axioms square_whole_section
#print axioms hexagon_whole_section
#print axioms regular_section_classification
#print axioms exists_doubling
#print axioms doubling_section_classification
#print axioms nonagon_face_pattern
#print axioms nonagon_unique_face
#print axioms heptagon_assigned_axis_counts
#print axioms heptagon_face_pattern
#print axioms nonagon_diagonal_section
#print axioms diagonal_hexagon_geometry
#print axioms hept_not_threefold
#print axioms tilted_pentagon_plane
#print axioms tilted_pentagon_corner_unique
#print axioms tilted_pentagon_corner_section
#print axioms octagon_whole_section_shape
#print axioms octagon_no_pentagonal_section
#print axioms octagon_tilt_geometry
#print axioms octagon_tilt_angle
#print axioms square_triangle_apex
#print axioms pentagon_triangle
#print axioms displayed_side_rounding
#print axioms corner_parameter_rounding
#print axioms square_triangle_angle_rounding

-- Whole-section shapes of the explicit polygons and the three-fold hexagon bridge.
#print axioms extremePoints_planeSection
#print axioms wholeSection_eq_planeSection
#print axioms plane_of_vertices
#print axioms hept4_whole_section
#print axioms hept5_whole_section
#print axioms hept6_whole_section
#print axioms hept4_corner_triangle
#print axioms hept5_corner_triangle
#print axioms heptG5_eq
#print axioms tilted_pentagon_section_shapes
#print axioms square_family_sections
#print axioms pentagon_family_sections
#print axioms octagon_tilt_rhombus
#print axioms diagonal_hexagon_ratio
#print axioms ThreefoldHexagon.strips
#print axioms no_heptagon_in_threefold_hexagon
