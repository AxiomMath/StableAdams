module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereHom
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab

attribute [-instance] CategoryTheory.catToReflQuiver

theorem sphereW_eq :
    sphereW = lamKIter 0 2 (𝟙_ PointedSSet.{0}) ≫ freeZeroUnitIso.hom := by
  unfold sphereW sphShift
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  change (freeSpectrum 2).map (λ_ (sphK 2 (𝟙_ PointedSSet.{0}))).inv ≫
    (freeSmashIso 2 (𝟙_ PointedSSet.{0}) (sphK 2 (𝟙_ PointedSSet.{0}))).inv ≫
    (freeSmashIso 2 (𝟙_ PointedSSet.{0}) (sphK 2 (𝟙_ PointedSSet.{0}))).hom ≫
    (freeSpectrum 2).map (λ_ (sphK 2 (𝟙_ PointedSSet.{0}))).hom ≫
    𝟙 _ ≫ lamKIter 0 2 (𝟙_ PointedSSet.{0}) ≫ freeZeroUnitIso.hom = _
  rw [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

end StableAdams.EilenbergMacLanePiZero
