module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.SimplexEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def nativeValuePointed (n : ℕ) : Pointed.{0} := ⟨nativePowerValue Y n, nativePowerBase Y n⟩

def nativeProductPointed (i j : ℕ) :
    PointedSmash.obj (nativeValuePointed Y i) (nativeValuePointed Y j) ⟶
      nativeValuePointed Y (i + j) :=
  PointedSmash.lift (nativePowerProduct Y (i := i) (j := j))
    (nativePowerProduct_base_left Y i j) (nativePowerProduct_base_right Y i j)

def nativeReadPointed (U : SimplexCategoryᵒᵖ) (n : ℕ) (z : simplexParameter U.unop.len) :
    (maySingularPower Y n).obj U ⟶ nativeValuePointed Y n :=
  ⟨fun a ↦ nativeSimplexRead Y U n a z, nativeSimplexRead_point Y U n z⟩

def nativeReadOrdered (U : SimplexCategoryᵒᵖ) (z : simplexParameter U.unop.len) :
    (is : List ℕ) → (orderedTensor (is.map (maySingularPower Y))).obj U ⟶
      nativeValuePointed Y is.sum :=
  List.rec (motive := fun is ↦ (orderedTensor (is.map (maySingularPower Y))).obj U ⟶
      nativeValuePointed Y is.sum)
    (nativeReadPointed Y U 0 z)
    (fun i is r ↦ PointedSmash.map (nativeReadPointed Y U i z) r ≫ nativeProductPointed Y i is.sum)

theorem maySingularPowerFold_read (U : SimplexCategoryᵒᵖ) (z : simplexParameter U.unop.len)
    (is : List ℕ) (x : (orderedTensor (is.map (maySingularPower Y))).obj U) :
    nativeSimplexRead Y U is.sum (((maySingularPowerFold Y is).app U).toFun x) z =
      (nativeReadOrdered Y U z is).toFun x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective x
    let c := ((maySingularPowerFold Y is).app U).toFun b
    change nativeSimplexRead Y U (i + is.sum)
      (((maySingularPowerMul Y i is.sum).app U).toFun (PointedSmash.mk a c)) z =
      nativePowerProduct Y (nativeSimplexRead Y U i a z) ((nativeReadOrdered Y U z is).toFun b)
    exact (maySingularPowerMul_read Y U i is.sum a c z).trans
      (congrArg (nativePowerProduct Y (nativeSimplexRead Y U i a z)) (ih b))

end StableAdams.EvenPicardSpectrum.MayRectification
