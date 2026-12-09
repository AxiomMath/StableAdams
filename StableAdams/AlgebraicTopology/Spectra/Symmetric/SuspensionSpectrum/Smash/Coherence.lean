module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.PointedSmashIsoCoherence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "F" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed
local notation "S" => freeSpectrum 0
local notation "a" => asCofSpectrum
local notation "t" => asCofSpectrumSmash

private theorem nativeCofObj (A : PtSSet.{0}) : (a A).obj = (S).obj ((F).obj A) := rfl

private theorem nativeTensor_hom (A B : PtSSet.{0}) :
    (t A B).hom.hom = Functor.LaxMonoidal.μ S ((F).obj A) ((F).obj B) ≫
      (S).map (pointwiseTensorIso A B).hom := rfl

private theorem nativeTensor_map_hom {A B : PtSSet.{0}} (f : A ⟶ B) :
    (asCofSpectrumMap f).hom = (S).map ((F).map f) := rfl

private theorem nativeTensor_left_hom (A : CofSp) {B C : CofSp} (f : B ⟶ C) :
    (A ◁ f).hom = A.obj ◁ f.hom := rfl

private theorem nativeTensor_right_hom {A B : CofSp} (f : A ⟶ B) (C : CofSp) :
    (f ▷ C).hom = f.hom ▷ C.obj := rfl

private theorem nativeTensor_swap_hom (A B : CofSp) :
    (β_ A B).hom.hom = (β_ A.obj B.obj).hom := rfl

private theorem nativeTensor_assoc_hom (A B C : CofSp) :
    (α_ A B C).hom.hom = (α_ A.obj B.obj C.obj).hom := rfl

set_option maxHeartbeats 1000000 in
theorem asCofSpectrumSmash_braiding (A B : PtSSet.{0}) :
    (β_ (a A) (a B)).hom ≫ (t B A).hom =
      (t A B).hom ≫ asCofSpectrumMap (smashSwap A B) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, nativeTensor_hom, nativeTensor_map_hom,
    nativeTensor_swap_hom, nativeCofObj, Category.assoc]
  rw [← reassoc_of% (freeZero_braided ((F).obj A) ((F).obj B)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    pointwiseTensorIso_braiding]

set_option maxHeartbeats 1000000 in
theorem asCofSpectrumSmash_associator (A B C : PtSSet.{0}) :
    (α_ (a A) (a B) (a C)).hom ≫ a A ◁ (t B C).hom ≫ (t A (smash B C)).hom =
      ((t A B).hom ▷ a C) ≫ (t (smash A B) C).hom ≫ asCofSpectrumMap (smashAssoc A B C) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, nativeTensor_hom, nativeTensor_map_hom,
    nativeTensor_left_hom, nativeTensor_right_hom, nativeTensor_assoc_hom, nativeCofObj, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc S ((F).obj A) (pointwiseTensorIso B C).hom,
    Functor.LaxMonoidal.μ_natural_left_assoc S (pointwiseTensorIso A B).hom ((F).obj C),
    ← Functor.LaxMonoidal.associativity_assoc S ((F).obj A) ((F).obj B) ((F).obj C)]
  simp only [← CategoryTheory.Functor.map_comp, pointwiseTensorIso_associator]

end StableAdams.EvenPicardSpectrum.MayRectification
