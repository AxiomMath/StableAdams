module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

set_option backward.isDefEq.respectTransparency false in
theorem nativeIndexedSwap_packed (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (x : ∀ i, (A i).obj U) (b : Bool) (n : ℕ) (l : List ι) :
    ((nativeIndexedSwap A n l).app U).toFun (packedTensor A U x b l) =
      packedTensor A U x b (swapAt n l) :=
  match n, l with
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, i :: l => by
    let t := packedTensor A U x b l
    let h := swapAt_map A n l
    let w := ((pointedOrderedSwap n (l.map A)).app U).toFun t
    change (((eqToHom (congrArg orderedTensor (congrArg (A i :: ·) h))).app U).toFun
        (PointedSmash.mk (x i) w)) =
      PointedSmash.mk (x i) (packedTensor A U x b (swapAt n l))
    rw [orderedTensor_cons_cast_mk (A i) h U (x i) w]
    exact congrArg (PointedSmash.mk (x i)) (nativeIndexedSwap_packed A U x b n l)

theorem nativeIndexedWord_packed (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (x : ∀ i, (A i).obj U) (b : Bool) (w : List ℕ) (l : List ι) :
    ((nativeIndexedWord A w l).app U).toFun (packedTensor A U x b l) =
      packedTensor A U x b (act w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons n w ih =>
    change ((nativeIndexedWord A w (swapAt n l)).app U).toFun
      (((nativeIndexedSwap A n l).app U).toFun (packedTensor A U x b l)) = _
    rw [nativeIndexedSwap_packed]
    exact ih _

end StableAdams.EvenPicardSpectrum.MayRectification
