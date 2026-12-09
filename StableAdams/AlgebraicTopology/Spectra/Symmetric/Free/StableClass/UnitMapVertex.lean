module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.SphereUnitClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.UnitAdjunct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 600000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SegalSphereSpectrum.SphereCells StableAdams.ConnectiveComplexKTheory.HZ StableAdams.GammaSpaceHomotopyTheory

theorem free_unit_post_vertex {E : SymmetricSpectrum} (f : 𝟙_ SymmetricSpectrum ⟶ E) :
    vertU ((freeSpectrumAdj 0).homEquiv _ E (freeZeroUnitIso.hom ≫ f)) =
      ((evSpectrum 0).map f).right.app (op ⦋0⦌) (sym0One (op ⦋0⦌)) := by
  rw [Adjunction.homEquiv_naturality_right]
  change ((evSpectrum 0).map f).right.app (op ⦋0⦌)
    (vertU ((freeSpectrumAdj 0).homEquiv _ _ freeZeroUnitIso.hom)) = _
  rw [free_unit_vertex]

theorem free_unit_post_zeroClass {E : SymmetricSpectrum} (f : 𝟙_ SymmetricSpectrum ⟶ E) :
    zeroClass (forgetSeq.obj E)
      (pt0 (RealizationPiZero.vertex
        (vertU ((freeSpectrumAdj 0).homEquiv _ E (freeZeroUnitIso.hom ≫ f))))) =
    (piSeq 0).map f sphereZeroClass := by
  erw [free_unit_post_vertex]
  exact (zeroClass_vertex_map (forgetSeq.map f) (sym0One (op ⦋0⦌))).symm

end StableAdams.EilenbergMacLanePiZero
