module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.AddEquiv
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroupNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite Simplicial HomotopicalAlgebra

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge
open StableAdams.EilenbergMacLaneRingSpectrum

attribute [local instance] stableModelStructure

theorem vtxOf_post {A E E' : SymmetricSpectrum}
    (f : (TK.obj A).obj (𝟙_ PointedSSet.{0}) ⟶ E) (g : E ⟶ E') :
    vtxOf A E' (f ≫ g) =
      ((MapG.obj (op A)).map g).right.app (op ⦋0⦌) (vtxOf A E f) := by
  apply rep_injective A E'
  rw [rep_vtxOf, rep_post, rep_vtxOf]

theorem sphereHom_strict (E : SymmetricSpectrum) (f : 𝟙_ SymmetricSpectrum ⟶ E) :
    sphereHomEquivTrue0 E (LS.map f) =
      zeroStageEquiv (omegaRep_omega E)
        (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E)
          (SSet.π₀.mk (vtxOf sphereA (omegaRep.obj E)
            ((eUnit sphereA).hom ≫ sphereW ≫ f ≫ omegaRepη.app E)))) := by
  have hA := free_cof_initial 2 (sphK 2 (𝟙_ PointedSSet.{0}))
  have : IsIso (LS.map sphereW) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ sphereW_WOmega
  have : IsIso (LS.map (omegaRepη.app E)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E)
  have h :
      (hoMapEquiv hA (omegaRep_rlp E)).symm
        (LS.map (eUnit sphereA).hom ≫ LS.map sphereW ≫ LS.map f ≫
          LS.map (omegaRepη.app E)) =
        SSet.π₀.mk (vtxOf sphereA (omegaRep.obj E)
          ((eUnit sphereA).hom ≫ sphereW ≫ f ≫ omegaRepη.app E)) := by
    apply (hoMapEquiv hA (omegaRep_rlp E)).injective
    rw [Equiv.apply_symm_apply, hoMapEquiv_mk, rep_vtxOf]
    simp only [Functor.map_comp]
  change zeroStageEquiv (omegaRep_omega E)
    (derivedSphereHGEquiv 2 2 (omegaRep_levelKan E) _) = _
  congr 2

theorem sphereHom_fibrant (E : SymmetricSpectrum)
    (hK : IsLevelKan E) (hΩ : IsOmegaSpectrum E)
    (f : 𝟙_ SymmetricSpectrum ⟶ E) :
    sphereHomEquivTrue0 E (LS.map f) =
      (piSeq 0).map (omegaRepη.app E)
        (zeroStageEquiv hΩ (derivedSphereHGEquiv 2 2 hK
          (SSet.π₀.mk (vtxOf sphereA E ((eUnit sphereA).hom ≫ sphereW ≫ f))))) := by
  rw [sphereHom_strict]
  have hv :
      SSet.π₀.mk (vtxOf sphereA (omegaRep.obj E)
        ((eUnit sphereA).hom ≫ sphereW ≫ f ≫ omegaRepη.app E)) =
      SSet.mapπ₀ ((MapG.obj (op sphereA)).map (omegaRepη.app E)).right
        (SSet.π₀.mk (vtxOf sphereA E ((eUnit sphereA).hom ≫ sphereW ≫ f))) := by
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      ((congrArg (vtxOf sphereA (omegaRep.obj E))
        (by simp only [Category.assoc] :
          (eUnit sphereA).hom ≫ sphereW ≫ f ≫ omegaRepη.app E =
            ((eUnit sphereA).hom ≫ sphereW ≫ f) ≫ omegaRepη.app E)).trans
        (vtxOf_post ((eUnit sphereA).hom ≫ sphereW ≫ f) (omegaRepη.app E)))
  rw [hv, derivedSphereHGEquiv_natural]
  exact zeroStageEquiv_natural hΩ (omegaRep_omega E) (omegaRepη.app E) _

theorem normalized_unit_representative (R : Type) [CommRing R] :
    normalized R (unitClass (coefficientSpectrum R)) =
      coefficientPiZeroNormalized R
        (zeroStageEquiv (coefficient_isOmegaSpectrum R)
          (derivedSphereHGEquiv 2 2 (coefficient_isLevelKan R)
            (SSet.π₀.mk (vtxOf sphereA (coefficientSpectrum R)
              ((eUnit sphereA).hom ≫ sphereW ≫ η[coefficientSpectrum R]))))) := by
  rw [unitClass, sphereHom_fibrant _ (coefficient_isLevelKan R)
    (coefficient_isOmegaSpectrum R)]
  exact normalized_replacement R _

end StableAdams.EilenbergMacLanePiZero
