module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.AppendIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Coherence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "Aₛ" => asCofSpectrum
local notation "Tₛ" => asCofSpectrumSmash
local notation "Fₛ" => asCofSpectrumMap

def pointedHeadSwap (A B C : PtSSet.{0}) : smash A (smash B C) ⟶ smash B (smash A C) :=
  (smashAssocIso A B C).inv ≫ smashMap (smashSwap A B) (𝟙 C) ≫
    (smashAssocIso B A C).hom

private def headSwap {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (A B R : C) : A ⊗ (B ⊗ R) ⟶ B ⊗ (A ⊗ R) :=
  (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom

private theorem headSwap_natural_tail {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (A B : C) {R S : C} (f : R ⟶ S) :
    headSwap A B R ≫ B ◁ A ◁ f = A ◁ B ◁ f ≫ headSwap A B S := by
  simp only [headSwap, Category.assoc]
  rw [← associator_naturality_right B A f, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

private theorem suspensionMap_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    Fₛ (f ≫ g) = Fₛ f ≫ Fₛ g := by
  exact (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_comp f g

private theorem suspensionMap_id (A : PtSSet.{0}) : Fₛ (𝟙 A) = 𝟙 (Aₛ A) :=
  (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id A

@[reassoc]
private theorem suspensionAssoc_inv (A B C : PtSSet.{0}) :
    (α_ (Aₛ A) (Aₛ B) (Aₛ C)).inv ≫ (Tₛ A B).hom ▷ Aₛ C ≫
        (Tₛ (smash A B) C).hom =
      Aₛ A ◁ (Tₛ B C).hom ≫ (Tₛ A (smash B C)).hom ≫ Fₛ (smashAssocIso A B C).inv := by
  have h := asCofSpectrumSmash_associator A B C
  have h' := congrArg (fun k => (α_ (Aₛ A) (Aₛ B) (Aₛ C)).inv ≫ k ≫
    Fₛ (smashAssocIso A B C).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, ← suspensionMap_comp,
    ← show (smashAssocIso A B C).hom = smashAssoc A B C from rfl,
    Iso.hom_inv_id, suspensionMap_id, Category.comp_id] using h'.symm

private theorem suspensionHeadSwap (A B C : PtSSet.{0}) :
    headSwap (Aₛ A) (Aₛ B) (Aₛ C) ≫ Aₛ B ◁ (Tₛ A C).hom ≫ (Tₛ B (smash A C)).hom =
      Aₛ A ◁ (Tₛ B C).hom ≫ (Tₛ A (smash B C)).hom ≫ Fₛ (pointedHeadSwap A B C) := by
  have h := asCofSpectrumSmash_natural (smashSwap A B) (𝟙 C)
  rw [suspensionMap_id, tensorHom_id] at h
  simp only [headSwap, Category.assoc]
  rw [asCofSpectrumSmash_associator B A C,
    ← comp_whiskerRight_assoc (β_ (Aₛ A) (Aₛ B)).hom (Tₛ B A).hom,
    asCofSpectrumSmash_braiding, comp_whiskerRight, Category.assoc,
    reassoc_of% h, suspensionAssoc_inv_assoc]
  rw [← suspensionMap_comp, ← suspensionMap_comp]
  rfl


def pointedOrderedSwap (i : ℕ) (l : List PtSSet.{0}) :
    orderedTensor l ⟶ orderedTensor (swapAt i l) :=
  match i, l with
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | 0, A :: B :: l => pointedHeadSwap A B (orderedTensor l)
  | _ + 1, [] => 𝟙 _
  | i + 1, A :: l => smashMap (𝟙 A) (pointedOrderedSwap i l)

private def literalOrderedSpectrumIso (l : List PtSSet.{0}) :
    tensorFam asCofSpectrum l ≅ asCofSpectrum (orderedTensor l) :=
  match l with
  | [] => orderedSpectrumIso []
  | A :: l => whiskerLeftIso (Aₛ A) (literalOrderedSpectrumIso l) ≪≫
      Tₛ A (orderedTensor l)

private theorem literalOrderedSpectrumIso_cons (A : PtSSet.{0}) (l : List PtSSet.{0}) :
    (literalOrderedSpectrumIso (A :: l)).hom =
      Aₛ A ◁ (literalOrderedSpectrumIso l).hom ≫ (Tₛ A (orderedTensor l)).hom := rfl

private theorem literalOrderedSpectrumIso_swap (i : ℕ) (l : List PtSSet.{0}) :
    swapFam asCofSpectrum i l ≫ (literalOrderedSpectrumIso (swapAt i l)).hom =
      (literalOrderedSpectrumIso l).hom ≫ Fₛ (pointedOrderedSwap i l) :=
  match i, l with
  | 0, [] => by simp only [swapFam, swapAt, pointedOrderedSwap, suspensionMap_id, Category.id_comp,
      Category.comp_id]
  | 0, [_] => by simp only [swapFam, swapAt, pointedOrderedSwap, suspensionMap_id, Category.id_comp,
      Category.comp_id]
  | 0, A :: B :: l => by
    change headSwap (Aₛ A) (Aₛ B) (tensorFam asCofSpectrum l) ≫
      (literalOrderedSpectrumIso (B :: A :: l)).hom =
      (literalOrderedSpectrumIso (A :: B :: l)).hom ≫ Fₛ (pointedHeadSwap A B (orderedTensor l))
    simp only [literalOrderedSpectrumIso_cons]
    change headSwap (Aₛ A) (Aₛ B) (tensorFam asCofSpectrum l) ≫
      (Aₛ B ◁ (Aₛ A ◁ (literalOrderedSpectrumIso l).hom ≫ (Tₛ A (orderedTensor l)).hom) ≫
        (Tₛ B (smash A (orderedTensor l))).hom) =
      (Aₛ A ◁ (Aₛ B ◁ (literalOrderedSpectrumIso l).hom ≫ (Tₛ B (orderedTensor l)).hom) ≫
        (Tₛ A (smash B (orderedTensor l))).hom) ≫ Fₛ (pointedHeadSwap A B (orderedTensor l))
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (headSwap_natural_tail (Aₛ A) (Aₛ B) (literalOrderedSpectrumIso l).hom),
      suspensionHeadSwap]
  | _ + 1, [] => by simp only [swapFam, swapAt, pointedOrderedSwap, suspensionMap_id, Category.id_comp,
      Category.comp_id]
  | i + 1, A :: l => by
    have h := asCofSpectrumSmash_natural (𝟙 A) (pointedOrderedSwap i l)
    rw [suspensionMap_id, id_tensorHom] at h
    change (Aₛ A ◁ swapFam asCofSpectrum i l) ≫ (Aₛ A ◁ (literalOrderedSpectrumIso (swapAt i l)).hom ≫
      (Tₛ A (orderedTensor (swapAt i l))).hom) =
      (Aₛ A ◁ (literalOrderedSpectrumIso l).hom ≫ (Tₛ A (orderedTensor l)).hom) ≫
        Fₛ (smashMap (𝟙 A) (pointedOrderedSwap i l))
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, literalOrderedSpectrumIso_swap i l,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, h]

private theorem whiskerComp_heq (A : CofSp) {L M P Q : CofSp} (h : L = M)
    {f : L ⟶ P} {g : M ⟶ P} (hfg : HEq f g) (k : A ⊗ P ⟶ Q) :
    HEq (A ◁ f ≫ k) (A ◁ g ≫ k) := by
  subst M
  rw [eq_of_heq hfg]

private theorem orderedSpectrumIso_hom_heq (l : List PtSSet.{0}) :
    HEq (orderedSpectrumIso l).hom (literalOrderedSpectrumIso l).hom :=
  match l with
  | [] => HEq.rfl
  | A :: l => whiskerComp_heq (Aₛ A) (orderedSpectrum_eq_tensorFam l)
      (orderedSpectrumIso_hom_heq l) (Tₛ A (orderedTensor l)).hom

private theorem orderedSpectrumIso_transport (l : List PtSSet.{0}) :
    eqToHom (orderedSpectrum_eq_tensorFam l) ≫ (literalOrderedSpectrumIso l).hom =
      (orderedSpectrumIso l).hom := by
  symm
  simpa only [eqToHom_refl, Category.comp_id] using
    (conj_eqToHom_iff_heq _ _ (orderedSpectrum_eq_tensorFam l) rfl).2 (orderedSpectrumIso_hom_heq l)

theorem orderedSpectrumIso_swap (i : ℕ) (l : List PtSSet.{0}) :
    eqToHom (orderedSpectrum_eq_tensorFam l) ≫ swapFam asCofSpectrum i l ≫
      eqToHom (orderedSpectrum_eq_tensorFam (swapAt i l)).symm ≫
        (orderedSpectrumIso (swapAt i l)).hom =
      (orderedSpectrumIso l).hom ≫ Fₛ (pointedOrderedSwap i l) := by
  rw [← orderedSpectrumIso_transport (swapAt i l),
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    literalOrderedSpectrumIso_swap, ← Category.assoc, orderedSpectrumIso_transport]

end StableAdams.EvenPicardSpectrum.MayRectification
