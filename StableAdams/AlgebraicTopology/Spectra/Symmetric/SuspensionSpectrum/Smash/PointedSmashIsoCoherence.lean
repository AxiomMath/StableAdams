module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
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
local notation "T" => pointwiseTensorIso

theorem pointwiseTensorIso_braiding (A B : PtSSet.{0}) :
    (β_ ((F).obj A) ((F).obj B)).hom ≫ (T B A).hom =
      (T A B).hom ≫ (F).map (smashSwap A B) := by
  apply PointedSSet.tensor_ext
  intro U x y
  change (T B A).hom.right.app U
      ((β_ ((F).obj A) ((F).obj B)).hom.right.app U (PointedSSet.smashMk x y)) =
    ((F).map (smashSwap A B)).right.app U
      ((T A B).hom.right.app U (PointedSSet.smashMk x y))
  rw [PointedSSet.braiding_hom_app_smashMk, pointwiseTensorIso_mk B A U y x,
    pointwiseTensorIso_mk A B U x y]
  rfl

theorem pointwiseTensorIso_associator (A B C : PtSSet.{0}) :
    (α_ ((F).obj A) ((F).obj B) ((F).obj C)).hom ≫
      (F).obj A ◁ (T B C).hom ≫ (T A (smash B C)).hom =
    ((T A B).hom ▷ (F).obj C) ≫ (T (smash A B) C).hom ≫
      (F).map (smashAssoc A B C) := by
  apply PointedSSet.tensor_ext
  intro U xy z
  obtain ⟨⟨x, y⟩, rfl⟩ := PointedSSet.smashMk_surjective xy
  change (T A (smash B C)).hom.right.app U
    (((F).obj A ◁ (T B C).hom).right.app U
      ((α_ ((F).obj A) ((F).obj B) ((F).obj C)).hom.right.app U
        (PointedSSet.smashMk (PointedSSet.smashMk x y) z))) =
    ((F).map (smashAssoc A B C)).right.app U
      ((T (smash A B) C).hom.right.app U
        (((T A B).hom ▷ (F).obj C).right.app U
          (PointedSSet.smashMk (PointedSSet.smashMk x y) z)))
  rw [PointedSSet.associator_hom_app_smashMk, PointedSSet.whiskerLeft_app_smashMk,
    PointedSSet.whiskerRight_app_smashMk, pointwiseTensorIso_mk B C U y z,
    pointwiseTensorIso_mk A B U x y, pointwiseTensorIso_mk A (smash B C) U x (PointedSmash.mk y z),
    pointwiseTensorIso_mk (smash A B) C U (PointedSmash.mk x y) z]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
