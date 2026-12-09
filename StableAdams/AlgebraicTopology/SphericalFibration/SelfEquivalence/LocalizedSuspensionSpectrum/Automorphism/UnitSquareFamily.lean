module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.SimplicialNerve.EnrichedUnitSquares
import all StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap

@[expose] public section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SectionedFibrationClassification.EnrichedUnitSquares StableAdams.SectionedFibrationClassification
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private K E up from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
attribute [local instance] symSimplicial

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{1,0} :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    ((Functor.whiskeringRight _ _ _).obj CategoryTheory.uliftFunctor.{1,0}))

private def liftSquare {S : SSet.{1}} {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C)
    (a : S ⟶ up.obj A) (b : S ⟶ up.obj B) (h : a ≫ up.map u = b ≫ up.map v) :
    S ⟶ up.obj (pullback u v) :=
  pullback.lift a b h ≫ (PreservesPullback.iso up u v).inv

private theorem liftSquare_fst {S : SSet.{1}} {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C)
    (a : S ⟶ up.obj A) (b : S ⟶ up.obj B) (h : a ≫ up.map u = b ≫ up.map v) :
    liftSquare u v a b h ≫ up.map (pullback.fst u v) = a := by
  unfold liftSquare
  rw [Category.assoc, ← PreservesPullback.iso_hom_fst, Iso.inv_hom_id_assoc, pullback.lift_fst]

private theorem liftSquare_snd {S : SSet.{1}} {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C)
    (a : S ⟶ up.obj A) (b : S ⟶ up.obj B) (h : a ≫ up.map u = b ≫ up.map v) :
    liftSquare u v a b h ≫ up.map (pullback.snd u v) = b := by
  unfold liftSquare
  rw [Category.assoc, ← PreservesPullback.iso_hom_snd, Iso.inv_hom_id_assoc, pullback.lift_snd]

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePositiveCentralSquareObject (p m : ℕ) : NativeCentralUnitSquares p :=
  ⟨⟨E X m, (asCofSpectrum (PtTop.sing (commonRealPointed X m))).property⟩⟩

private abbrev B (p m : ℕ) := nativePositiveCentralSquareObject X p m

open private post pre from StableAdams.AlgebraicTopology.SimplicialNerve.EnrichedUnitSquares
open private fullWhisker_eq from StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare

private theorem fullPost {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    (P : ObjectProperty C) {Y Z : SimplicialFull C P} (f : Y ⟶ Z) (A : SimplicialFull C P) :
    eHomWhiskerLeft SSet.{0} A f = ((sHomFunctor C).obj (op A.obj)).map f.hom := rfl

private theorem compatible (p m : ℕ) :
    nativePositiveEnrichedSingMap X m ≫ up.map (post (B X p m) (B X p m)) =
      nativePositiveCentralEnrichedSingMap X p m ≫ up.map (pre (B X p m) (B X p m)) := by
  unfold post pre
  rw [fullPost, fullWhisker_eq]
  exact (Classical.choose_spec (nativePositiveCentralEnrichedSingMap_all_labels X p m)).2.symm

def nativePositiveCentralSquareFamily (p m : ℕ) :
    K X m ⟶ up.obj (EnrichedUnitSquares.Hom (B X p m) (B X p m)) :=
  liftSquare _ _ _ _ (compatible X p m)

theorem nativePositiveCentralSquareFamily_raw (p m : ℕ) :
    nativePositiveCentralSquareFamily X p m ≫ up.map (projectRaw.map (B X p m) (B X p m)) =
      nativePositiveEnrichedSingMap X m := liftSquare_fst _ _ _ _ (compatible X p m)

theorem nativePositiveCentralSquareFamily_reflected (p m : ℕ) :
    nativePositiveCentralSquareFamily X p m ≫ up.map ((nativeCentralReflected p).map (B X p m) (B X p m)) =
      nativePositiveCentralEnrichedSingMap X p m := liftSquare_snd _ _ _ _ (compatible X p m)

end StableAdams.EvenPicardSpectrum.MayRectification
