module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedActionRestriction
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem tensor_id_whisker_comp {C : Type*} [Category C] [MonoidalCategory C]
    {A B P Q R S : C} (f : A ⟶ B) (g : P ⟶ Q) (h : Q ⟶ S)
    (k : P ⟶ R) (l : R ⟶ S) (e : g ≫ h = k ≫ l) :
    (f ⊗ₘ g) ≫ (B ◁ h) = (A ◁ k) ≫ (f ⊗ₘ l) := by
  rw [← id_tensorHom B h, ← id_tensorHom A k, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, e]

private theorem tensor_restrict_cons {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' T T' S S' : C} (f : A ⟶ A') (r : B ⟶ B') (i : B ⟶ T) (i' : B' ⟶ T')
    (μ : A ⊗ T ⟶ S) (μ' : A' ⊗ T' ⟶ S') (p : S ⟶ S') (q : T ⟶ T')
    (ht : r ≫ i' = i ≫ q) (h : (f ⊗ₘ q) ≫ μ' = μ ≫ p) :
    (f ⊗ₘ r) ≫ ((A' ◁ i') ≫ μ') = ((A ◁ i) ≫ μ) ≫ p := by
  rw [← Category.assoc (f ⊗ₘ r), tensor_id_whisker_comp f r i' i q ht,
    Category.assoc, h, Category.assoc]

theorem orderedSpectrumIso_restriction {L K : SSet.{0}} (f : K ⟶ L) (xs : List PtSSet.{0}) :
    orderedCofibrantRestriction f xs ≫ (orderedSpectrumIso (xs.map (ptCotensor K))).hom =
      (orderedSpectrumIso (xs.map (ptCotensor L))).hom ≫
        asCofSpectrumMap (orderedCotensorRestriction f xs) := by
  induction xs with
  | nil =>
    let J := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
    let i := (orderedSpectrumIso []).hom
    have hm : J.map (𝟙 (ptS0 : PtSSet.{0})) = 𝟙 _ := J.map_id _
    exact (Category.id_comp i).trans
      ((congrArg (i ≫ ·) hm).trans (Category.comp_id i)).symm
  | cons A xs ih =>
    let AL := ptCotensor L A
    let AK := ptCotensor K A
    let TL := orderedTensor (xs.map (ptCotensor L))
    let TK := orderedTensor (xs.map (ptCotensor K))
    let φ := cotensorRestriction f A
    let ψ := orderedCotensorRestriction f xs
    let iL := (orderedSpectrumIso (xs.map (ptCotensor L))).hom
    let iK := (orderedSpectrumIso (xs.map (ptCotensor K))).hom
    let r := orderedCofibrantRestriction f xs
    exact tensor_restrict_cons (C := CofSp) (asCofSpectrumMap φ) r iL iK
      (asCofSpectrumSmash AL TL).hom (asCofSpectrumSmash AK TK).hom
      (asCofSpectrumMap (smashMap φ ψ)) (asCofSpectrumMap ψ) ih
      (asCofSpectrumSmash_natural φ ψ)

end StableAdams.EvenPicardSpectrum.MayRectification
