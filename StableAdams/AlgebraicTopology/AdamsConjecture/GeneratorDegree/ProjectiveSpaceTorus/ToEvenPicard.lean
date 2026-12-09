module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderClassifier

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private realPower from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
  (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e)

/-- The actual geometric projective torus classifier into the realized even Picard space. -/
def placProjectiveLinePicardClassifier :
    C(Torus (realPower q), SSet.toTop.obj (StableAdams.EvenPicardSpectrum.evenPicardSpace p)) :=
  (realizedSpectrumMap (placStrictCylinderClassifier p q (fractureToKuIsoOfRow p q e) hpq)).comp
    (placProjectiveTorusToStrictCylinderZero p q hpq e he)

variable (x : placProjectiveSingular _⦋0⦌)

private abbrev z := RealizationPiZero.vertex x
private abbrev basePoint := vertex (realPower q) (z x)
private abbrev torusPiOne := FundamentalGroup (Torus (realPower q)) (basePoint q x)

end StableAdams.PLocalStableAdamsConjecture
