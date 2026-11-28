module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Pairing
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def maySingularPower : ℕ → PtSSet.{0} :=
  Nat.rec ptS0 (fun n _ ↦ PtTop.sing (mayRealPower Y (n + 1)))

def smashSwap (A B : PtSSet.{0}) : smash A B ⟶ smash B A where
  app U := PointedSmash.lift (fun x y ↦ PointedSmash.mk y x)
    PointedSmash.mk_point_right PointedSmash.mk_point_left
  naturality V W θ := PointedSmash.hom_ext fun _ _ ↦ rfl

def maySingularPowerMul (i j : ℕ) :
    smash (maySingularPower Y i) (maySingularPower Y j) ⟶ maySingularPower Y (i + j) := by
  cases i with
  | zero =>
    exact (unitorS0 (maySingularPower Y j)).inv ≫ eqToHom (congrArg (maySingularPower Y) (Nat.zero_add j).symm)
  | succ i =>
    cases j with
    | zero =>
      exact smashSwap (maySingularPower Y (i + 1)) ptS0 ≫
        (unitorS0 (maySingularPower Y (i + 1))).inv
    | succ j =>
      exact maySingularTensor Y (Nat.zero_lt_succ i) (Nat.zero_lt_succ j)

def maySingularPowerFold : (is : List ℕ) →
    orderedTensor (is.map (maySingularPower Y)) ⟶ maySingularPower Y is.sum :=
  List.rec (motive := fun is ↦ orderedTensor (is.map (maySingularPower Y)) ⟶ maySingularPower Y is.sum)
    (𝟙 ptS0) (fun i is h ↦ smashMap (𝟙 (maySingularPower Y i)) h ≫ maySingularPowerMul Y i is.sum)

end StableAdams.EvenPicardSpectrum.MayRectification
