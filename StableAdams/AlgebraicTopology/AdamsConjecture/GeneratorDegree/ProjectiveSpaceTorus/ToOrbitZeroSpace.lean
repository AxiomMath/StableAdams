module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToEvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderBarComparison

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private realPower from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
  (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e)

private abbrev E := placStrictAdamsCylinder p q (fractureToKuIsoOfRow p q e)
private abbrev cylinderMap := placProjectiveTorusToStrictCylinderZero p q hpq e he

/-- The actual map into the zero space of the sequential Ω-spectrum replacement of the orbit. -/
def placProjectiveToOrbitOmegaZero :=
  (realizedSpectrumMap (E p q e).qUnitHom).comp (cylinderMap p q hpq e he)

variable (x : placProjectiveSingular _⦋0⦌)

private abbrev v := vertex (realPower q) (RealizationPiZero.vertex x)
private abbrev I := placStrictCylinderToCorrectedActionBarIso p q (fractureToKuIsoOfRow p q e) hpq

omit x in
/-- The actual rank-one square commutes through the sequential replacement of the even spectrum. -/
theorem placProjectiveToOrbitOmegaZero_classifier_square :
    let k := placStrictCylinderClassifier p q (fractureToKuIsoOfRow p q e) hpq
    (realizedSpectrumMap (qMapHom k)).comp (placProjectiveToOrbitOmegaZero p q hpq e he) =
      (realizedSpectrumMap (evenPicardSpectrum p).qUnitHom).comp
        (placProjectiveLinePicardClassifier p q hpq e he) := by
  let k := placStrictCylinderClassifier p q (fractureToKuIsoOfRow p q e) hpq
  let F := cylinderMap p q hpq e he
  change (realizedSpectrumMap (qMapHom k)).comp ((realizedSpectrumMap (E p q e).qUnitHom).comp F) =
    (realizedSpectrumMap (evenPicardSpectrum p).qUnitHom).comp ((realizedSpectrumMap k).comp F)
  have hk : (E p q e).qUnitHom ≫ qMapHom k = k ≫ (evenPicardSpectrum p).qUnitHom :=
    (qUnitNat.naturality k).symm
  simp only [← ContinuousMap.comp_assoc, ← realizedSpectrumMap_comp, hk]

end StableAdams.PLocalStableAdamsConjecture
