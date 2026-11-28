module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Invariance
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantReplacement
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CoequalizerMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

def cylinderStableFunctor : (WalkingParallelPair ⥤ Stable.{u}) ⥤ Stable.{u} := cylinderFunctor

def coequalizerFunctor : (WalkingParallelPair ⥤ Stable.{u}) ⥤ Stable.{u} where
  obj X := coequalizer (X.map left) (X.map right)
  map f := coequalizerMap f
  map_id X := by
    apply coequalizer.hom_ext
    simp only [π_coequalizerMap, NatTrans.id_app, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply coequalizer.hom_ext
    simp only [π_coequalizerMap, π_coequalizerMap_assoc, NatTrans.comp_app, Category.assoc]

def collapseNat : cylinderStableFunctor.{u} ⟶ coequalizerFunctor where
  app X := StableAdams.HomotopyCoequalizerCylinder.cylinderToCoequalizer (X.map left) (X.map right)
  naturality X Y f := by
    change _ = _ ≫ coequalizerMap f
    rw [← StableAdams.HomotopyCoequalizerCylinder.coequalizerComparison_eq f]
    exact (StableAdams.HomotopyCoequalizerCylinder.cylinderToCoequalizer_naturality
      (f.app zero) (f.app one) (f.naturality left) (f.naturality right)).symm

def augmentedCylinder : replacementFunctor.{u} ⋙ cylinderStableFunctor ⟶ cylinderStableFunctor :=
  { app X := cylinderStableFunctor.map (augmentation.app X)
    naturality X Y f := by
      change cylinderStableFunctor.map (replacementFunctor.map f) ≫
        cylinderStableFunctor.map (augmentation.app Y) =
        cylinderStableFunctor.map (augmentation.app X) ≫ cylinderStableFunctor.map f
      rw [← cylinderStableFunctor.map_comp, ← cylinderStableFunctor.map_comp]
      exact congrArg cylinderStableFunctor.map (augmentation.naturality f) }

def derivedFunctor : (WalkingParallelPair ⥤ Stable.{u}) ⥤ Stable.{u} :=
  replacementFunctor ⋙ coequalizerFunctor

def collapsedCylinder : replacementFunctor.{u} ⋙ cylinderStableFunctor ⟶ derivedFunctor :=
  { app X := collapseNat.app (replacementFunctor.obj X)
    naturality _ _ f := collapseNat.naturality (replacementFunctor.map f) }

theorem augmentedCylinder_weak (X : WalkingParallelPair ⥤ Stable.{u}) :
    Spectrum.IsStableWeakEquivalence (augmentedCylinder.app X) :=
  cylinderFunctor_weak (augmentation.app X) (augmentation_stable X)

theorem collapsedCylinder_weak (X : WalkingParallelPair ⥤ Stable.{u}) :
    Spectrum.IsStableWeakEquivalence (collapsedCylinder.app X) :=
  @StableAdams.HomotopyCoequalizerCylinder.cylinderToCoequalizer_weak _ _ _ _ (replacement_pair_mono X)

theorem augmentedCylinder_structure (X : WalkingParallelPair ⥤ Stable.{u}) :
    base ((replacementFunctor.obj X).map left) ((replacementFunctor.obj X).map right) ≫
      augmentedCylinder.app X = (augmentation.app X).app one ≫ base (X.map left) (X.map right) :=
  StableAdams.HomotopyCoequalizerCylinder.base_map _ _
    ((augmentation.app X).naturality left) ((augmentation.app X).naturality right)

theorem augmentedCylinder_interval (X : WalkingParallelPair ⥤ Stable.{u}) :
    homotopy ((replacementFunctor.obj X).map left) ((replacementFunctor.obj X).map right) ≫
      augmentedCylinder.app X =
        Spectrum.tensorMapLeft ((augmentation.app X).app zero) interval ≫
          homotopy (X.map left) (X.map right) :=
  StableAdams.HomotopyCoequalizerCylinder.homotopy_map _ _
    ((augmentation.app X).naturality left) ((augmentation.app X).naturality right)

theorem collapsedCylinder_structure (X : WalkingParallelPair ⥤ Stable.{u}) :
    base ((replacementFunctor.obj X).map left) ((replacementFunctor.obj X).map right) ≫
      collapsedCylinder.app X = coequalizer.π _ _ :=
  StableAdams.HomotopyCoequalizerCylinder.base_toCoequalizer _ _

theorem collapsedCylinder_interval (X : WalkingParallelPair ⥤ Stable.{u}) :
    homotopy ((replacementFunctor.obj X).map left) ((replacementFunctor.obj X).map right) ≫
      collapsedCylinder.app X =
        StableAdams.HomotopyCoequalizerCylinder.intervalProjection ((replacementFunctor.obj X).obj zero) ≫
          (replacementFunctor.obj X).map left ≫ coequalizer.π _ _ :=
  StableAdams.HomotopyCoequalizerCylinder.homotopy_toCoequalizer _ _

theorem derivedFunctor_weak {X Y : WalkingParallelPair ⥤ Stable.{u}} (f : X ⟶ Y)
    (hf : ∀ k, Spectrum.IsStableWeakEquivalence (f.app k)) :
    Spectrum.IsStableWeakEquivalence (derivedFunctor.map f) := by
  have hw : WeakEquivalence (replacementFunctor.map f) := by
    rw [pairWeakEquivalence_iff]
    intro k
    exact (weakEquivalence_iff (C := Stable.{u}) _).2
      ((StablePushoutMayerVietoris.wQ_iff _).2 (replacementFunctor_weak f hf k))
  exact (StablePushoutMayerVietoris.wQ_iff _).1 ((weakEquivalence_iff (C := Stable.{u}) _).1
    (coequalizerMap_weakEquivalence (replacementFunctor.map f)))

end StableAdams.SequentialDerivedCoequalizer
