module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import all Mathlib.CategoryTheory.Iso
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "fromPt" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed

theorem pointwiseTensorIso_mk (A B : PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (x : A.obj U) (y : B.obj U) :
    (pointwiseTensorIso A B).hom.right.app U
      (PointedSSet.smashMk (X := (fromPt).obj A) (Y := (fromPt).obj B) x y) =
      PointedSmash.mk x y := (rfl)

theorem pointwiseTensorIso_rightUnit (A : PtSSet.{0}) :
    (pointwiseTensorIso A ptS0).hom ≫ (fromPt).map (rightUnitFold A) =
      ((fromPt).obj A ◁ pointwiseUnitMap) ≫ (ρ_ ((fromPt).obj A)).hom := by
  apply PointedSSet.tensor_ext
  intro U x y
  change ((fromPt).map (rightUnitFold A)).right.app U
    ((pointwiseTensorIso A ptS0).hom.right.app U (PointedSSet.smashMk x y)) =
      (ρ_ ((fromPt).obj A)).hom.right.app U
        (( (fromPt).obj A ◁ pointwiseUnitMap).right.app U (PointedSSet.smashMk x y))
  refine (congrArg (fun z : ((fromPt).obj (smash A ptS0)).right.obj U ↦
    ((fromPt).map (rightUnitFold A)).right.app U z)
      (pointwiseTensorIso_mk A ptS0 U x y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : (((fromPt).obj A) ⊗ 𝟙_ PointedSSet.{0}).right.obj U ↦
    (ρ_ ((fromPt).obj A)).hom.right.app U z)
      (PointedSSet.whiskerLeft_app_smashMk pointwiseUnitMap x y)).symm
  rcases (show ULift.{0} Bool from y) with ⟨b⟩
  cases b
  · change ((fromPt).obj A).point U =
      (ρ_ ((fromPt).obj A)).hom.right.app U
        (PointedSSet.smashMk x ((𝟙_ PointedSSet.{0}).point U))
    rw [(PointedSSet.smashMk_eq_point_iff).2 (Or.inr rfl), PointedSSet.app_point]
  · exact rfl

end StableAdams.EvenPicardSpectrum.MayRectification
