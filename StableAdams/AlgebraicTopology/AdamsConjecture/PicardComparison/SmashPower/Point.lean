module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def nativePowerValue : ℕ → Type :=
  Nat.rec Bool (fun n _ ↦ RV Y (n + 1))

def nativePowerBase : (n : ℕ) → nativePowerValue Y n :=
  Nat.rec (motive := nativePowerValue Y) false (fun n _ ↦ rpt Y (n + 1))

def nativePowerProduct {i j : ℕ} (a : nativePowerValue Y i) (b : nativePowerValue Y j) :
    nativePowerValue Y (i + j) := by
  cases i with
  | zero =>
    exact (Nat.zero_add j).symm ▸ (if (show Bool from a) then b else nativePowerBase Y j)
  | succ i =>
    cases j with
    | zero => exact if (show Bool from b) then a else nativePowerBase Y (i + 1)
    | succ j => exact tV Y (i := i + 1) (j := j + 1) a b

theorem nativePowerProduct_base_pos {i j : ℕ} (a : nativePowerValue Y (i + 1))
    (b : nativePowerValue Y (j + 1)) :
    nativePowerProduct Y (nativePowerBase Y (i + 1)) b = nativePowerBase Y (i + 1 + (j + 1)) ∧
      nativePowerProduct Y a (nativePowerBase Y (j + 1)) = nativePowerBase Y (i + 1 + (j + 1)) :=
  ⟨tV_pt_left (X := Y) (Nat.zero_lt_succ i) (Nat.zero_lt_succ j) b,
    tV_pt_right (X := Y) (Nat.zero_lt_succ i) (Nat.zero_lt_succ j) a⟩

end StableAdams.EvenPicardSpectrum.MayRectification
