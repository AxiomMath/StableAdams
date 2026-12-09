module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedStableGroup
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward naturality of the actual derived stable-group transport

The original Γ cylinder map commutes with the actual spectral replacement roof
in every stable degree. Its inverse coordinate square uses only the constructed
additive equivalences, not an inverse Γ map. Provenance: fracture-adams.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerCylinder WalkingParallelPair WalkingParallelPairHom
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B B' : GammaSpace.{u}} (f : B ⟶ B) (f' : B' ⟶ B')
  (i : B ⟶ B') (hi : f ≫ i = i ≫ f') (n : ℤ)
local notation "X" => parallelPair (C := Spectrum)
  (𝟙 B.nabla) (GammaSpace.nablaMap f)
local notation "X'" => parallelPair (C := Spectrum)
  (𝟙 B'.nabla) (GammaSpace.nablaMap f')
local notation "d" => parallelPairHom (𝟙 B.nabla) (GammaSpace.nablaMap f)
  (𝟙 B'.nabla) (GammaSpace.nablaMap f')
  (GammaSpace.nablaMap i) (GammaSpace.nablaMap i) (by simp) (nabla_parallelMap i i hi)
local notation "A" => StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X
local notation "A'" => StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X'
local notation "Q" => StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X
local notation "Q'" => StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X'
local notation "P" => StableAdams.SequentialDerivedCoequalizer.cylinderStableFunctor.map
  (StableAdams.SequentialDerivedCoequalizer.replacementFunctor.map d)
local notation "G" => GammaSpace.nablaMap (gammaCylinderMap i i (by simp) hi)
local notation "D" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor.map d

/-- Actual forward equivariant Γ maps commute with the constructed stable-group isomorphisms. -/
theorem endomorphismDerivedStableIso_natural :
    stableHomotopyGroupMap G n ≫ (endomorphismDerivedStableIso f' n).hom =
      (endomorphismDerivedStableIso f n).hom ≫ stableHomotopyGroupMap D n := by
  have ha : IsIso (stableHomotopyGroupMap A n) := StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_weak X n
  have hc : IsIso (stableHomotopyGroupMap (endomorphismComparison f) n) :=
    (stableFunctor n).map_isIso (endomorphismComparison f)
  have hn : A ≫ endomorphismComparison f ≫ G =
      P ≫ A' ≫ endomorphismComparison f' :=
    (congrArg (A ≫ ·) (endomorphismComparison_natural f f' i hi).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ endomorphismComparison f')
          (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.naturality d).symm).trans
            (Category.assoc _ _ _)))
  have hq : P ≫ Q' = Q ≫ D :=
    StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.naturality d
  apply (cancel_epi (stableHomotopyGroupMap (endomorphismComparison f) n)).1
  apply (cancel_epi (stableHomotopyGroupMap A n)).1
  have hL : stableHomotopyGroupMap A n ≫ (stableHomotopyGroupMap (endomorphismComparison f) n ≫
      (stableHomotopyGroupMap G n ≫ (endomorphismDerivedStableIso f' n).hom)) =
      stableHomotopyGroupMap (A ≫ endomorphismComparison f ≫ G) n ≫
        (endomorphismDerivedStableIso f' n).hom :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (endomorphismDerivedStableIso f' n).hom) (Category.assoc _ _ _).symm)).trans
        (congrArg (· ≫ (endomorphismDerivedStableIso f' n).hom)
          ((congrArg (stableHomotopyGroupMap A n ≫ ·)
            (stableHomotopyGroupMap_comp (endomorphismComparison f) G n).symm).trans
              (stableHomotopyGroupMap_comp A (endomorphismComparison f ≫ G) n).symm))
  have hR : stableHomotopyGroupMap (P ≫ A' ≫ endomorphismComparison f') n ≫
      (endomorphismDerivedStableIso f' n).hom =
      stableHomotopyGroupMap P n ≫ (stableHomotopyGroupMap A' n ≫
        (stableHomotopyGroupMap (endomorphismComparison f') n ≫ (endomorphismDerivedStableIso f' n).hom)) :=
    (congrArg (· ≫ (endomorphismDerivedStableIso f' n).hom)
      ((stableHomotopyGroupMap_comp P (A' ≫ endomorphismComparison f') n).trans
        (congrArg (stableHomotopyGroupMap P n ≫ ·) (stableHomotopyGroupMap_comp A' (endomorphismComparison f') n)))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (stableHomotopyGroupMap P n ≫ ·) (Category.assoc _ _ _)))
  have h₁ : stableHomotopyGroupMap A n ≫ (stableHomotopyGroupMap (endomorphismComparison f) n ≫
      (stableHomotopyGroupMap G n ≫ (endomorphismDerivedStableIso f' n).hom)) =
      stableHomotopyGroupMap P n ≫ (stableHomotopyGroupMap A' n ≫
        (stableHomotopyGroupMap (endomorphismComparison f') n ≫ (endomorphismDerivedStableIso f' n).hom)) :=
    hL.trans ((congrArg (fun t => stableHomotopyGroupMap t n ≫
      (endomorphismDerivedStableIso f' n).hom) hn).trans hR)
  have h₂ : stableHomotopyGroupMap P n ≫ (stableHomotopyGroupMap A' n ≫
      (stableHomotopyGroupMap (endomorphismComparison f') n ≫ (endomorphismDerivedStableIso f' n).hom)) =
      stableHomotopyGroupMap P n ≫ stableHomotopyGroupMap Q' n :=
    congrArg (stableHomotopyGroupMap P n ≫ ·)
      ((Category.assoc _ _ _).symm.trans (endomorphismDerivedStableIso_roof f' n))
  have h₃ : stableHomotopyGroupMap P n ≫ stableHomotopyGroupMap Q' n = stableHomotopyGroupMap Q n ≫ stableHomotopyGroupMap D n :=
    (stableHomotopyGroupMap_comp P Q' n).symm.trans
      ((congrArg (fun t => stableHomotopyGroupMap t n) hq).trans (stableHomotopyGroupMap_comp Q D n))
  have h₄ : stableHomotopyGroupMap Q n ≫ stableHomotopyGroupMap D n =
      stableHomotopyGroupMap A n ≫ (stableHomotopyGroupMap (endomorphismComparison f) n ≫
        ((endomorphismDerivedStableIso f n).hom ≫ stableHomotopyGroupMap D n)) :=
    (congrArg (· ≫ stableHomotopyGroupMap D n) (endomorphismDerivedStableIso_roof f n).symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (stableHomotopyGroupMap A n ≫ ·) (Category.assoc _ _ _)))
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Every original class has the same actual forward image before or after derived transport. -/
theorem endomorphismDerivedStableEquiv_natural
    (a : (GammaSpace.nabla (gammaCylinder (𝟙 B) f)).stableHomotopyGroup n) :
    endomorphismDerivedStableEquiv f' n (stableHomotopyGroupMap G n a) =
      stableHomotopyGroupMap D n (endomorphismDerivedStableEquiv f n a) :=
  ConcreteCategory.congr_hom (endomorphismDerivedStableIso_natural f f' i hi n) a

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
