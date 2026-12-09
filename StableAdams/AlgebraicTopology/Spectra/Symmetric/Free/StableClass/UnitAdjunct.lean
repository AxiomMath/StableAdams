module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.SegalSphere
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section
namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SegalSphereSpectrum.SphereCells

theorem free_unit_adjunct :
    (freeSpectrumAdj 0).homEquiv _ _ freeZeroUnitIso.hom =
      (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).hom := by
  exact adj0_homEquiv_freeZeroUnitIso.trans
    (ev0_ε.trans (sphere_one_restrict.trans PointedSSet.smashPowFunctor_ε))

theorem free_unit_vertex :
    vertU ((freeSpectrumAdj 0).homEquiv _ _ freeZeroUnitIso.hom) = sym0One (op ⦋0⦌) := by
  rw [free_unit_adjunct]
  change (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).hom.right.app (op ⦋0⦌)
    (PointedSSet.tensorUnitSimplex (op ⦋0⦌)) = _
  rw [PointedSSet.smashPowUnitIso_hom_app_tensorUnitSimplex]
  rfl

end StableAdams.EilenbergMacLanePiZero
