module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.AddEquiv
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitRepresentative
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitClass
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.UnitMapVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.EilenbergMacLaneRingSpectrum
attribute [-instance] CategoryTheory.catToReflQuiver

variable (R : Type) [CommRing R]

abbrev coefficientVertex := ((evSpectrum 0).obj (coefficientSpectrum R)).right.obj (op ⦋0⦌)

def vertexCoordinate (x : coefficientVertex R) : R :=
  ((((coefficientHRIso R).hom.f 0).app (op ⦋0⦌) x : Vec R (FinPt.of 1))).1 1

theorem coordinate_vertex (x : coefficientVertex R) :
    (((coefficientHRIso R).hom.f 0).app (op ⦋0⦌) x : Vec R (FinPt.of 1)) =
      vtxM (vertexCoordinate R x) := by
  apply Subtype.ext
  funext s
  fin_cases s
  · exact ((((coefficientHRIso R).hom.f 0).app (op ⦋0⦌) x : Vec R (FinPt.of 1))).2
  · rfl

theorem normalized_vertex_class (x : coefficientVertex R) :
    coefficientPiZeroNormalized R
      (zeroClass (forgetSeq.obj (coefficientSpectrum R)) (pt0 (RealizationPiZero.vertex x))) =
    vertexCoordinate R x := by
  change (vertexAddEquiv R).symm
    ((Spectrum.stableHomotopyGroupMap (coefficientHRIso R).hom 0).hom
      (zeroClass (forgetSeq.obj (coefficientSpectrum R)) (pt0 (RealizationPiZero.vertex x)))) = _
  erw [zeroClass_vertex_map]
  have h := coordinate_vertex R x
  erw [h]
  exact (vertexAddEquiv R).symm_apply_apply _

theorem normalized_strict (f : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R) :
    normalized R (cls f) =
      vertexCoordinate R
        (vertU ((freeSpectrumAdj 0).homEquiv _ _ (freeZeroUnitIso.hom ≫ f))) := by
  change normalized R (sphereHomEquivTrue0 _ (LS.map f)) = _
  erw [sphereHom_fibrant _ (coefficient_isLevelKan R) (coefficient_isOmegaSpectrum R)]
  erw [normalized_replacement, sphere_stable_class]
  erw [← free_unit_post_zeroClass f]
  exact normalized_vertex_class R _

end StableAdams.EilenbergMacLanePiZero
