module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem orderedSpectrum_eq_tensorFam (l : List PtSSet.{0}) :
    orderedSpectrum l = tensorFam asCofSpectrum l := by
  induction l with
  | nil => rfl
  | cons A l ih => exact congrArg (asCofSpectrum A ⊗ ·) ih

theorem orderedSpectrumIso_cons_hom (A : PtSSet.{0}) (l : List PtSSet.{0}) :
    (orderedSpectrumIso (A :: l)).hom =
      asCofSpectrum A ◁ (orderedSpectrumIso l).hom ≫
        (asCofSpectrumSmash A (orderedTensor l)).hom := rfl

def orderedSpectrumAppend (r : List PtSSet.{0}) :
    (l : List PtSSet.{0}) → orderedSpectrum (l ++ r) ≅ orderedSpectrum l ⊗ orderedSpectrum r :=
  List.rec (motive := fun l ↦ orderedSpectrum (l ++ r) ≅ orderedSpectrum l ⊗ orderedSpectrum r)
    (λ_ (orderedSpectrum r)).symm
    (fun A l ih ↦ whiskerLeftIso (asCofSpectrum A) ih ≪≫
      (α_ (asCofSpectrum A) (orderedSpectrum l) (orderedSpectrum r)).symm)

private theorem whiskerAssoc_heq (A : CofSp) {L R W L' R' W' : CofSp}
    (hL : L = L') (hR : R = R') (hW : W = W') (m : W ⟶ L ⊗ R) (m' : W' ⟶ L' ⊗ R')
    (h : HEq m m') :
    HEq (A ◁ m ≫ (α_ A L R).inv) (A ◁ m' ≫ (α_ A L' R').inv) := by
  subst L' R' W'
  exact heq_of_eq (congrArg (fun f : W ⟶ L ⊗ R ↦ A ◁ f ≫ (α_ A L R).inv) (eq_of_heq h))

private theorem leftUnitor_inv_heq {A B : CofSp} (h : A = B) : HEq (λ_ A).inv (λ_ B).inv := by
  subst B
  rfl

theorem orderedSpectrumAppend_eq_appIso (l r : List PtSSet.{0}) :
    HEq (orderedSpectrumAppend r l).hom (appIso asCofSpectrum l r).hom := by
  induction l with
  | nil =>
    change HEq (λ_ (orderedSpectrum r)).inv (λ_ (tensorFam asCofSpectrum r)).inv
    exact leftUnitor_inv_heq (orderedSpectrum_eq_tensorFam r)
  | cons A l ih =>
    change HEq
      (asCofSpectrum A ◁ (orderedSpectrumAppend r l).hom ≫
        (α_ (asCofSpectrum A) (orderedSpectrum l) (orderedSpectrum r)).inv)
      (asCofSpectrum A ◁ (appIso asCofSpectrum l r).hom ≫
        (α_ (asCofSpectrum A) (tensorFam asCofSpectrum l) (tensorFam asCofSpectrum r)).inv)
    exact whiskerAssoc_heq (asCofSpectrum A) (orderedSpectrum_eq_tensorFam l)
      (orderedSpectrum_eq_tensorFam r) (orderedSpectrum_eq_tensorFam (l ++ r))
      _ _ ih

end StableAdams.EvenPicardSpectrum.MayRectification
