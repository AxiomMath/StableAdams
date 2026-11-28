module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoop
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.RightUnitor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

theorem eFree_unit (n : ℕ) (K : PointedSSet.{0}) :
    (eFree n K).hom.app (𝟙_ PointedSSet.{0}) ≫ (freeSpectrum n).map (ρ_ K).hom =
      (eUnit ((freeSpectrum n).obj K)).hom := by
  change (freeSmashIso n K (𝟙_ PointedSSet.{0})).hom ≫
    (freeSpectrum n).map (ρ_ K).hom = _
  apply (cancel_epi (freeSmashIso n K (𝟙_ PointedSSet.{0})).inv).1
  rw [Iso.inv_hom_id_assoc]
  exact (VEnr.freeSmashIso_inv_unitor n K).symm

theorem phiG_vertex (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum n).obj K ⟶ E) :
    fromUnit _ (((phiG n K).hom.app E).right.app (op ⦋0⦌)
      (vtxOf ((freeSpectrum n).obj K) E ((eUnit ((freeSpectrum n).obj K)).hom ≫ f))) =
    curry ((ρ_ K).hom ≫ (freeSpectrumAdj n).homEquiv K E f) := by
  rw [← fromUnit_comp]
  apply ((adjG n K).homEquiv (𝟙_ PointedSSet.{0}) E).symm.injective
  rw [phiG_homEquiv]
  change rep _ _ (vtxOf _ _ _) = _
  rw [rep_vtxOf, adjG_homEquiv_symm, uncurry_curry,
    Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    ← Category.assoc, eFree_unit]

def spherePoint (m : ℕ) (Z : PointedSSet.{0})
    (f : sphK m (𝟙_ PointedSSet.{0}) ⟶ Z) :
    𝟙_ PointedSSet.{0} ⟶ (pLoopF m).obj Z :=
  curry ((ρ_ (sphK m (𝟙_ PointedSSet.{0}))).hom ≫ f) ≫ (sphMapIso m Z).hom

theorem spherePoint_zero (Z : PointedSSet.{0}) (f : 𝟙_ PointedSSet.{0} ⟶ Z) :
    spherePoint 0 Z f = f := by
  change curry ((ρ_ (𝟙_ PointedSSet.{0})).hom ≫ f) ≫ (unitHomIso Z).hom = f
  rw [← unitors_equal, curry_natural_right]
  change (unitHomIso (𝟙_ PointedSSet.{0})).inv ≫
    (ihom (𝟙_ PointedSSet.{0})).map f ≫ (unitHomIso Z).hom = f
  rw [unitHomIso_natural, Iso.inv_hom_id_assoc]

end StableAdams.EilenbergMacLanePiZero
