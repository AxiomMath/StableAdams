module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizer
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open WalkingParallelPair WalkingParallelPairHom

set_option backward.isDefEq.respectTransparency false
universe u v w
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer

variable (X : WalkingParallelPair ⥤ Stable.{u})
  {D : Type v} [Category.{w} D] (L : Spectrum.{u} ⥤ D)
  [L.IsLocalization RelativeCategoryHammocks.stableWeakEquivalences]

def derivedIso : L.obj (cylinderStableFunctor.obj X) ≅ L.obj (derivedFunctor.obj X) :=
  (Localization.isoOfHom L RelativeCategoryHammocks.stableWeakEquivalences
    (augmentedCylinder.app X) (augmentedCylinder_weak X)).symm ≪≫
  Localization.isoOfHom L RelativeCategoryHammocks.stableWeakEquivalences
    (collapsedCylinder.app X) (collapsedCylinder_weak X)

theorem augmentation_derivedIso :
    L.map (augmentedCylinder.app X) ≫ (derivedIso X L).hom =
      L.map (collapsedCylinder.app X) := by
  change (Localization.isoOfHom L RelativeCategoryHammocks.stableWeakEquivalences
    (augmentedCylinder.app X) (augmentedCylinder_weak X)).hom ≫ _ = _
  simp only [derivedIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  rfl

theorem derivedIso_endpoint_zero :
    L.map (tensorEndpoint (X.obj zero) 0) ≫
        (L.map (homotopy (X.map left) (X.map right)) ≫ (derivedIso X L).hom) =
      L.map (X.map left) ≫
        (L.map (base (X.map left) (X.map right)) ≫ (derivedIso X L).hom) := by
  rw [← Category.assoc, ← L.map_comp, endpoint_zero, L.map_comp, Category.assoc]

theorem derivedIso_endpoint_one :
    L.map (tensorEndpoint (X.obj zero) 1) ≫
        (L.map (homotopy (X.map left) (X.map right)) ≫ (derivedIso X L).hom) =
      L.map (X.map right) ≫
        (L.map (base (X.map left) (X.map right)) ≫ (derivedIso X L).hom) := by
  rw [← Category.assoc, ← L.map_comp, endpoint_one, L.map_comp, Category.assoc]

theorem derivedIso_natural {Y : WalkingParallelPair ⥤ Stable.{u}} (f : X ⟶ Y) :
    L.map (cylinderStableFunctor.map f) ≫ (derivedIso Y L).hom =
      (derivedIso X L).hom ≫ L.map (derivedFunctor.map f) := by
  let e := Localization.isoOfHom L RelativeCategoryHammocks.stableWeakEquivalences
    (augmentedCylinder.app X) (augmentedCylinder_weak X)
  apply (cancel_epi e.hom).1
  change L.map (augmentedCylinder.app X) ≫ _ = L.map (augmentedCylinder.app X) ≫ _
  rw [← Category.assoc, ← L.map_comp, ← augmentedCylinder.naturality f,
    L.map_comp, Category.assoc, augmentation_derivedIso,
    ← Category.assoc (L.map (augmentedCylinder.app X)), augmentation_derivedIso,
    ← L.map_comp, ← L.map_comp]
  exact congrArg L.map (collapsedCylinder.naturality f)

end StableAdams.SequentialDerivedCoequalizer
