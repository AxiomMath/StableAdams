module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.AdjunctVertex
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.IteratedLevelIso
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoopNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

theorem curry_tensor_point {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D]
    (A B X Z : D) (g : B ⟶ X) (σ : A ⊗ X ⟶ Z) :
    curry ((ρ_ (A ⊗ B)).hom ≫ A ◁ g ≫ σ) =
      (curry ((ρ_ B).hom ≫ g) ≫ (ihom B).map (curry σ)) ≫ IhomComp.phi A B Z := by
  apply uncurry_injective
  rw [uncurry_curry, IteratedCotensorLevelIso.uncurry_comp_phi, uncurry_natural_right, uncurry_curry,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq,
    uncurry_natural_left, uncurry_curry, MonoidalCategory.whiskerLeft_comp,
    rightUnitor_tensor_hom]
  simp only [Category.assoc]

theorem spherePoint_succ (m : ℕ) (X Z : PointedSSet.{0})
    (g : sphK m (𝟙_ PointedSSet.{0}) ⟶ X) (σ : PointedSSet.circle ⊗ X ⟶ Z) :
    spherePoint (m + 1) Z (PointedSSet.circle ◁ g ≫ σ) =
      spherePoint m X g ≫ (pLoopF m).map (curry σ) := by
  change curry ((ρ_ (PointedSSet.circle ⊗ sphK m (𝟙_ PointedSSet.{0}))).hom ≫
      PointedSSet.circle ◁ g ≫ σ) ≫
    (asIso (IhomComp.phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) Z)).inv ≫
      (sphMapIso m (Ωs.obj Z)).hom = _
  have h : IhomComp.phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) Z ≫
      (asIso (IhomComp.phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) Z)).inv ≫
      (sphMapIso m (Ωs.obj Z)).hom = (sphMapIso m (Ωs.obj Z)).hom :=
    IsIso.hom_inv_id_assoc _ _
  rw [curry_tensor_point]
  simp only [Category.assoc]
  rw [h, sphMapIso_natural]
  rfl

end StableAdams.EilenbergMacLanePiZero
