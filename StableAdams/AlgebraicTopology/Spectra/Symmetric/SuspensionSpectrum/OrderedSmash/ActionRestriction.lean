module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.CotensorRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem map_comp_square {D C : Type*} [Category D] [Category C]
    (J : D ⥤ C) {a b c d : D} (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c) (k : c ⟶ d)
    (e : f ≫ g = h ≫ k) : J.map f ≫ J.map g = J.map h ≫ J.map k := by
  rw [← J.map_comp, e, J.map_comp]

private theorem paste_action_restriction {C : Type*} [Category C] {A B D E R S : C}
    (a : A ⟶ B) (b : B ⟶ R) (c : R ⟶ S) (d : B ⟶ D) (e : D ⟶ S)
    (f : A ⟶ E) (g : E ⟶ D) (h : b ≫ c = d ≫ e) (k : f ≫ g = a ≫ d) :
    (a ≫ b) ≫ c = f ≫ g ≫ e := by
  rw [Category.assoc, h, ← Category.assoc a, ← k, Category.assoc]

set_option maxHeartbeats 100000 in
theorem cofibrantOrderedAction_restriction {L K : SSet.{0}} (f : K ⟶ L)
    {xs : List PtSSet.{0}} {C : PtSSet.{0}} (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) :
    cofibrantOrderedAction F ≫ asCofSpectrumMap (cotensorRestriction f C) =
      orderedCofibrantRestriction f xs ≫
        cofibrantOrderedAction (smashMap (plus.map f) (𝟙 _) ≫ F) := by
  let J := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  let G := smashMap (plus.map f) (𝟙 (orderedTensor xs)) ≫ F
  exact paste_action_restriction (C := CofSp)
    (orderedSpectrumIso (xs.map (ptCotensor L))).hom (J.map (orderedAction F))
    (J.map (cotensorRestriction f C)) (J.map (orderedCotensorRestriction f xs))
    (J.map (orderedAction G)) (orderedCofibrantRestriction f xs)
    (orderedSpectrumIso (xs.map (ptCotensor K))).hom
    (map_comp_square J (orderedAction F) (cotensorRestriction f C)
      (orderedCotensorRestriction f xs) (orderedAction G) (orderedAction_restriction f F))
    (orderedSpectrumIso_restriction f xs)

end StableAdams.EvenPicardSpectrum.MayRectification
