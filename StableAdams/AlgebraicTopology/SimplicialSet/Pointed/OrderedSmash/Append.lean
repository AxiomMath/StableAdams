module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedAction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def orderedTensorAppend (r : List PtSSet.{0}) :
    (l : List PtSSet.{0}) → orderedTensor (l ++ r) ≅ smash (orderedTensor l) (orderedTensor r) :=
  List.rec (motive := fun l ↦ orderedTensor (l ++ r) ≅ smash (orderedTensor l) (orderedTensor r))
    (unitorS0 (orderedTensor r))
    (fun A l ih ↦ smashMapIso (Iso.refl A) ih ≪≫
      (smashAssocIso A (orderedTensor l) (orderedTensor r)).symm)

theorem orderedTensorAppend_cons_apply (A : PtSSet.{0}) (l r : List PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (a : A.obj U) (b : (orderedTensor (l ++ r)).obj U) :
    (((orderedTensorAppend r (A :: l)).hom.app U).toFun (PointedSmash.mk a b)) =
      let p := (((orderedTensorAppend r l).hom.app U).toFun b)
      (((smashAssocIso A (orderedTensor l) (orderedTensor r)).inv.app U).toFun
        (PointedSmash.mk a p)) := rfl

theorem orderedTensorAppend_nil_apply (r : List PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (b : (orderedTensor r).obj U) :
    (((orderedTensorAppend r []).hom.app U).toFun b) =
      PointedSmash.mk (X := ptS0.{0}.obj U) (⟨true⟩ : ULift.{0} Bool) b := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
