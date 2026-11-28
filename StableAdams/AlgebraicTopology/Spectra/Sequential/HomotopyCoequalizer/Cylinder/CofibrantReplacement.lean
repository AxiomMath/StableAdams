module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantPair
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

set_option backward.isDefEq.respectTransparency false

universe u v
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer

def initialArrowFunctor (C : Type u) [Category.{v} C] [HasInitial C] : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel
abbrev Stable := StableAdams.HomotopyCoequalizerCylinder.Stable
attribute [local instance] SequentialStableModelStructure.stableModelCategory

theorem stable_trivialFibrations :
    (trivialFibrations Stable.{u} : MorphismProperty Spectrum.{u}) =
      trivialFibrations Spectrum.{u} :=
  PointedSimplicialSetModel.QLocalData.fibQ_inf_wQ_eq StablePushoutMayerVietoris.stableData StablePushoutMayerVietoris.stableData_A4

def strictFirstStable :
    FunctorialFactorizationData (cofibrations Stable.{u}) (trivialFibrations Stable.{u}) :=
  StrictSequentialSpectrumModel.StrictModel.strictFact₁.ofLE le_rfl (by rw [stable_trivialFibrations])

def firstPairData :=
  functorialFactorizationDataCofibrations (C := Stable.{u}) strictFirstStable

def replacementFunctor : (WalkingParallelPair ⥤ Stable.{u}) ⥤
    (WalkingParallelPair ⥤ Stable.{u}) :=
  initialArrowFunctor _ ⋙ firstPairData.Z

def augmentation : replacementFunctor.{u} ⟶ 𝟭 _ where
  app X := firstPairData.p.app (Arrow.mk (initial.to X))
  naturality X Y f := firstPairData.p.naturality ((initialArrowFunctor _).map f)

instance replacement_cofibrant (X : WalkingParallelPair ⥤ Stable.{u}) :
    IsCofibrant (replacementFunctor.obj X) := by
  rw [isCofibrant_iff]
  have h := firstPairData.hi (Arrow.mk (initial.to X))
  have he : initial.to (replacementFunctor.obj X) =
      firstPairData.i.app (Arrow.mk (initial.to X)) := Subsingleton.elim _ _
  rw [he]
  exact ⟨h⟩

instance augmentation_fibration (X : WalkingParallelPair ⥤ Stable.{u}) :
    Fibration (augmentation.app X) := ⟨(firstPairData.hp (Arrow.mk (initial.to X))).1⟩

instance augmentation_weak (X : WalkingParallelPair ⥤ Stable.{u}) :
    WeakEquivalence (augmentation.app X) := ⟨(firstPairData.hp (Arrow.mk (initial.to X))).2⟩

theorem augmentation_level (X : WalkingParallelPair ⥤ Stable.{u}) (k : WalkingParallelPair) :
    Spectrum.IsLevelFibration ((augmentation.app X).app k) ∧
      Spectrum.IsLevelWeakEquivalence ((augmentation.app X).app k) := by
  have h : trivialFibrations (WalkingParallelPair ⥤ Stable.{u}) (augmentation.app X) :=
    firstPairData.hp (Arrow.mk (initial.to X))
  have hk : trivialFibrations Stable.{u} ((augmentation.app X).app k) :=
    (show _ from congrArg (fun W : MorphismProperty (WalkingParallelPair ⥤ Stable.{u}) ↦
      W (augmentation.app X)) (trivialFibrations_pair (C := Stable.{u}))).mp h k
  exact (show _ from congrArg (fun W : MorphismProperty Spectrum.{u} ↦
    W ((augmentation.app X).app k)) stable_trivialFibrations).mp hk

theorem augmentation_stable (X : WalkingParallelPair ⥤ Stable.{u}) (k : WalkingParallelPair) :
    Spectrum.IsStableWeakEquivalence ((augmentation.app X).app k) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (augmentation_level X k).2

theorem replacement_pair_strict (X : WalkingParallelPair ⥤ Stable.{u}) :
    Spectrum.IsStrictCofibration (pairArrow (replacementFunctor.obj X)) :=
  (cofibration_iff (C := Stable.{u}) _).1
    (StableAdams.HomotopyCoequalizerCylinder.cofibrant_pairArrow (replacementFunctor.obj X))

instance replacement_pair_mono (X : WalkingParallelPair ⥤ Stable.{u}) (n : ℕ) :
    Mono (PtSSet.toSSet.map ((pairArrow (replacementFunctor.obj X)).f n)) :=
  (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 ((replacement_pair_strict X).mono_f n)

theorem replacementFunctor_weak {X Y : WalkingParallelPair ⥤ Stable.{u}} (f : X ⟶ Y)
    (hf : ∀ k, Spectrum.IsStableWeakEquivalence (f.app k)) :
    ∀ k, Spectrum.IsStableWeakEquivalence ((replacementFunctor.map f).app k) := by
  intro k
  change RelativeCategoryHammocks.stableWeakEquivalences _
  have hY : RelativeCategoryHammocks.stableWeakEquivalences ((augmentation.app Y).app k) := augmentation_stable Y k
  apply RelativeCategoryHammocks.stableWeakEquivalences.of_postcomp _ _ hY
  have h := congrArg (fun z ↦ z.app k) (augmentation.naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h]
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (augmentation_stable X k) (hf k)

end StableAdams.SequentialDerivedCoequalizer
