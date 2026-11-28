module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Pushforward
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PermCat StableAdams.SectionedFibrationClassification.Shuffle

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {P Q : PermCat.{u}} (F : StrictPermFunctor P Q) {ι : Type v} (x : ι → P.Obj)

theorem strictPerm_tensorFam (l : List ι) :
    F.obMap (tensorFam x l) = tensorFam (fun i ↦ F.obMap (x i)) l := by
  induction l with
  | nil => exact F.obMap_unit
  | cons i l ih =>
    change F.obMap (P.tensorOb (x i) (tensorFam x l)) =
      Q.tensorOb (F.obMap (x i)) (tensorFam (fun j ↦ F.obMap (x j)) l)
    rw [F.obMap_tensor, ih]

theorem strictPerm_swapVal :
    ∀ (n : ℕ) (l : List ι), F.morMap (swapVal x n l) =
      swapVal (fun i ↦ F.obMap (x i)) n l
  | 0, [] => by
    rw [swapVal_of_le x 0 [] (by simp), swapVal_of_le _ 0 [] (by simp),
      F.morMap_ident, strictPerm_tensorFam F x]
  | 0, [a] => by
    rw [swapVal_of_le x 0 [a] (by simp), swapVal_of_le _ 0 [a] (by simp),
      F.morMap_ident, strictPerm_tensorFam F x]
  | 0, a :: b :: l => by
    rw [swapVal_zero, swapVal_zero, F.morMap_tensor, F.morMap_ident,
      F.morMap_sym, strictPerm_tensorFam F x]
  | n + 1, [] => by
    rw [swapVal_of_le x _ [] (by simp), swapVal_of_le _ _ [] (by simp),
      F.morMap_ident, strictPerm_tensorFam F x]
  | n + 1, a :: l => by
    rw [swapVal_succ, swapVal_succ, F.morMap_tensor, F.morMap_ident,
      strictPerm_swapVal n l]

theorem strictPerm_wordVal (w : List ℕ) (l : List ι) :
    F.morMap (wordVal x w l) = wordVal (fun i ↦ F.obMap (x i)) w l := by
  induction w generalizing l with
  | nil => rw [wordVal_nil, wordVal_nil, F.morMap_ident, strictPerm_tensorFam F x]
  | cons n w ih =>
    rw [wordVal_cons, F.morMap_comp, wordVal_cons]
    congr 1
    · exact strictPerm_swapVal F x n l
    · exact ih _

end StableAdams.EvenPicardSpectrum.MayRectification
