module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.PointedSmashIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "F" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed

theorem pointwiseTensorIso_leftUnit (A : PtSSet.{0}) :
    (pointwiseTensorIso ptS0 A).hom ≫ (F).map (unitorS0 A).inv =
      (pointwiseUnitMap ▷ (F).obj A) ≫ (λ_ ((F).obj A)).hom := by
  apply PointedSSet.tensor_ext
  intro U x y
  change ((F).map (unitorS0 A).inv).right.app U
    ((pointwiseTensorIso ptS0 A).hom.right.app U (PointedSSet.smashMk x y)) =
      (λ_ ((F).obj A)).hom.right.app U
        ((pointwiseUnitMap ▷ (F).obj A).right.app U (PointedSSet.smashMk x y))
  rw [pointwiseTensorIso_mk ptS0 A U x y, PointedSSet.whiskerRight_app_smashMk]
  rcases (show ULift.{0} Bool from x) with ⟨b⟩
  cases b
  · change ((F).obj A).point U =
      (λ_ ((F).obj A)).hom.right.app U
        (PointedSSet.smashMk ((𝟙_ PointedSSet.{0}).point U) y)
    rw [(PointedSSet.smashMk_eq_point_iff).2 (Or.inl rfl), PointedSSet.app_point]
  · exact rfl

end StableAdams.EvenPicardSpectrum.MayRectification
