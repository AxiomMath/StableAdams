module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.AppendIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Append
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.TensorAppend
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.InverseAssociator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.LeftUnit
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "F" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
local notation "a" => asCofSpectrum
local notation "t" => asCofSpectrumSmash

private theorem append_transfer_post (A : PtSSet.{0}) {D E U : PtSSet.{0}} {W : CofSp}
    (k : W ⟶ a D) (d : D ⟶ E) (y : smash A E ⟶ U) :
    (a A ◁ k ≫ (t A D).hom) ≫ (F).map (smashMap (𝟙 A) d ≫ y) =
      a A ◁ k ≫ a A ◁ (F).map d ≫ (t A E).hom ≫ (F).map y := by
  rw [(F).map_comp, Category.assoc, ← Category.assoc ((t A D).hom),
    cofTensor_left_read, Category.assoc]

private theorem append_transfer_step (A B C D : PtSSet.{0}) {L R W : CofSp}
    (m : W ⟶ L ⊗ R) (i : L ⟶ a B) (j : R ⟶ a C) (k : W ⟶ a D) (d : D ⟶ smash B C)
    (h : m ≫ (i ⊗ₘ j) ≫ (t B C).hom = k ≫ (F).map d) :
    (a A ◁ m ≫ (α_ (a A) L R).inv) ≫ ((a A ◁ i ≫ (t A B).hom) ⊗ₘ j) ≫
        (t (smash A B) C).hom =
      (a A ◁ k ≫ (t A D).hom) ≫ (F).map (smashMap (𝟙 A) d ≫ (smashAssocIso A B C).inv) := by
  let y := (smashAssocIso A B C).inv
  let b : a B ⊗ a C ⟶ a (smash B C) := (t B C).hom
  let d' : a D ⟶ a (smash B C) := (F).map d
  let u : a A ⊗ a B ⟶ a (smash A B) := (t A B).hom
  let v : a (smash A B) ⊗ a C ⟶ a (smash (smash A B) C) := (t (smash A B) C).hom
  let x : a A ⊗ a (smash B C) ⟶ a (smash A (smash B C)) := (t A (smash B C)).hom
  let y' : a (smash A (smash B C)) ⟶ a (smash (smash A B) C) := (F).map y
  have hs := tensor_append_cons (C := CofSp) (A := a A) m i j k b d' u v x y' h (cofAssoc_inv A B C)
  exact (Category.assoc _ _ _).trans (hs.trans (append_transfer_post A k d y).symm)

theorem orderedSpectrumIso_append (l r : List PtSSet.{0}) :
    (orderedSpectrumAppend r l).hom ≫
      ((orderedSpectrumIso l).hom ⊗ₘ (orderedSpectrumIso r).hom) ≫
      (t (orderedTensor l) (orderedTensor r)).hom =
    (orderedSpectrumIso (l ++ r)).hom ≫ asCofSpectrumMap (orderedTensorAppend r l).hom := by
  induction l with
  | nil =>
    exact tensor_append_left_unit (orderedSpectrumIso r).hom (orderedSpectrumIso []).hom
      (t ptS0 (orderedTensor r)).hom ((F).mapIso (unitorS0 (orderedTensor r)))
      (asCofSpectrumSmash_leftUnit (orderedTensor r))
  | cons A l ih =>
    exact append_transfer_step A (orderedTensor l) (orderedTensor r) (orderedTensor (l ++ r))
      (orderedSpectrumAppend r l).hom (orderedSpectrumIso l).hom (orderedSpectrumIso r).hom
      (orderedSpectrumIso (l ++ r)).hom (orderedTensorAppend r l).hom ih

end StableAdams.EvenPicardSpectrum.MayRectification
