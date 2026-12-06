import NgonsOnCube.Defs
import NgonsOnCube.Statements
import NgonsOnCube.Basic
import NgonsOnCube.Triangle
import NgonsOnCube.Hexagon
import NgonsOnCube.Contact
import NgonsOnCube.Rigid
import NgonsOnCube.Nonagon
import NgonsOnCube.Dodecagon
import NgonsOnCube.Square
import NgonsOnCube.Frame
import NgonsOnCube.Octagon
import NgonsOnCube.Constants
import NgonsOnCube.Pentagon
import NgonsOnCube.TiltedPentagon
import NgonsOnCube.SinPoly
import NgonsOnCube.Heptagon
import NgonsOnCube.Heptagon6
import NgonsOnCube.OctagonCore
import NgonsOnCube.OctagonClass
import NgonsOnCube.HeptagonClass
import NgonsOnCube.SquareBound
import NgonsOnCube.ContactPatterns
import NgonsOnCube.OddContact
import NgonsOnCube.DecagonFinal
import NgonsOnCube.PentagonBound
import NgonsOnCube.Existence
import NgonsOnCube.Misc
import NgonsOnCube.WidthConst
import NgonsOnCube.WidthCompare
import NgonsOnCube.WidthFrame
import NgonsOnCube.WidthTie
import NgonsOnCube.WidthAngles
import NgonsOnCube.WidthDescent
import NgonsOnCube.WidthStat
import NgonsOnCube.WidthMain
import NgonsOnCube.PentagonFinal
import NgonsOnCube.SectionShapes
import NgonsOnCube.HexagonStrips
import NgonsOnCube.SectionInstances

/-!
# NgonsOnCube

Root module: importing it builds everything that is claimed as verified.
The diagonal-width lemma is proved in `WidthMain.lean` (modules `Width*.lean`), and
`PentagonFinal.lean` uses it to prove the pentagon classification unconditionally.
The whole-section shapes of the paper's explicit polygons are in `SectionShapes.lean` and
`SectionInstances.lean`; the three-fold hexagon strip presentation is in `HexagonStrips.lean`.
-/
