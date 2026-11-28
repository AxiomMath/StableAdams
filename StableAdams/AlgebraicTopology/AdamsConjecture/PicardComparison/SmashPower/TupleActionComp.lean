module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointActionProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι : Type}

theorem nativeSmallLabelAct_sorted_comp (r : ι → ℕ) (f : ∀ i, SM X (r i)) (l : List ι)
    (x : ∀ i, smallValue X (r i)) {n : ℕ} (e : (l.map r).sum = n)
    (u v g : SM X n) (y : smallValue X n)
    (hu : nativeSmallLabelAct X n u (e ▸ packedPowerValue (smallPointed X) r x true l) = y)
    (h : u * v = (show SM X n from mcast e (orderedLabel (P := selfEqDiscreteFixedSmash X) f l)) * g) :
    nativeSmallLabelAct X n v y =
      nativeSmallLabelAct X n g (e ▸ packedPowerValue (smallPointed X) r
        (fun i ↦ nativeSmallLabelAct X (r i) (f i) (x i)) true l) := by
  let a := e ▸ packedPowerValue (smallPointed X) r x true l
  let F : SM X (l.map r).sum := orderedLabel (P := selfEqDiscreteFixedSmash X) f l
  let W : SM X n := mcast (P := selfEqDiscreteFixedSmash X) e F
  have he : nativeSmallLabelAct X n W a =
      e ▸ packedPowerValue (smallPointed X) r
        (fun i ↦ nativeSmallLabelAct X (r i) (f i) (x i)) true l :=
    (nativeSmallLabelAct_cast X e F _).trans
      (congrArg (fun b ↦ e ▸ b) (nativeSmallLabelAct_packed X r f x true l))
  calc
    _ = nativeSmallLabelAct X n v (nativeSmallLabelAct X n u a) := congrArg _ hu.symm
    _ = nativeSmallLabelAct X n (u * v) a := (nativeSmallLabelAct_mul X n u v a).symm
    _ = nativeSmallLabelAct X n (W * g) a := congrArg (fun b ↦ nativeSmallLabelAct X n b a) h
    _ = nativeSmallLabelAct X n g (nativeSmallLabelAct X n W a) :=
      nativeSmallLabelAct_mul X n _ _ _
    _ = _ := congrArg _ he

end StableAdams.EvenPicardSpectrum.MayRectification
