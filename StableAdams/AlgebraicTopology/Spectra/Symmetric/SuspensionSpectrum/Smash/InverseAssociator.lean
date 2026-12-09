module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Coherence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "F" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
local notation "a" => asCofSpectrum
local notation "t" => asCofSpectrumSmash

private theorem inverse_comp_square {C : Type*} [Category C] {A B L R : C}
    (e : A ≅ B) (v : L ≅ R) (f : B ⟶ R) (g : A ⟶ L)
    (h : e.hom ≫ f = g ≫ v.hom) :
    e.inv ≫ g = f ≫ v.inv := by
  have hc := congrArg (fun x ↦ e.inv ≫ x ≫ v.inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using hc.symm

set_option maxHeartbeats 650000 in
theorem cofAssoc_inv (A B C : PtSSet.{0}) :
    (α_ (a A) (a B) (a C)).inv ≫ (t A B).hom ▷ a C ≫ (t (smash A B) C).hom =
      a A ◁ (t B C).hom ≫ (t A (smash B C)).hom ≫ (F).map (smashAssocIso A B C).inv := by
  let e := α_ (a A) (a B) (a C)
  let v := (F).mapIso (smashAssocIso A B C)
  let f : a A ⊗ (a B ⊗ a C) ⟶ a (smash A (smash B C)) :=
    a A ◁ (t B C).hom ≫ (t A (smash B C)).hom
  let s : (a A ⊗ a B) ⊗ a C ⟶ a (smash A B) ⊗ a C := (t A B).hom ▷ a C
  let h' : a (smash A B) ⊗ a C ⟶ a (smash (smash A B) C) := (t (smash A B) C).hom
  have h : e.hom ≫ f = (s ≫ h') ≫ v.hom :=
    (asCofSpectrumSmash_associator A B C).trans (Category.assoc s h' v.hom).symm
  exact (inverse_comp_square e v f (s ≫ h') h).trans (Category.assoc _ _ _)

set_option maxHeartbeats 650000 in
theorem cofTensor_left_read (A : PtSSet.{0}) {B C : PtSSet.{0}} (g : B ⟶ C) :
    (t A B).hom ≫ (F).map (smashMap (𝟙 A) g) = a A ◁ (F).map g ≫ (t A C).hom := by
  let u : a B ⟶ a C := (F).map g
  let m : a A ⊗ a C ⟶ a (smash A C) := (t A C).hom
  calc
    _ = (asCofSpectrumMap (𝟙 A) ⊗ₘ u) ≫ m := (asCofSpectrumSmash_natural (𝟙 A) g).symm
    _ = (𝟙 (a A) ⊗ₘ u) ≫ m :=
      congrArg (fun f : a A ⟶ a A ↦ (f ⊗ₘ u) ≫ m) ((F).map_id A)
    _ = _ := congrArg (· ≫ m) (id_tensorHom (a A) u)

end StableAdams.EvenPicardSpectrum.MayRectification
