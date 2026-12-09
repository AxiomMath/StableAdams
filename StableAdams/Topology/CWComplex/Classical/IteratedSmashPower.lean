module

public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.FlatSmashCompactlyGenerated
public import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set TopologicalSpace
noncomputable section
universe u
namespace StableAdams.IteratedSmashPower
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.ArithmeticFractureSquare.CWFlatSmash

variable (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]

def Y : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => (comb P n).eval.X

instance topY : (n : ℕ) → TopologicalSpace (Y P n)
  | 0 => inferInstanceAs (TopologicalSpace PUnit.{u+1})
  | n+1 => (comb P n).eval.top

def comparison : (n : ℕ) → Q P n ≃ₜ Y P n
  | 0 => zeroHomeo P
  | n+1 => positiveHomeo P n

instance cgY (n : ℕ) : UCompactlyGeneratedSpace.{u} (Y P n) :=
  uCompactlyGeneratedSpace_of_coinduced (comparison P n).continuous
    (comparison P n).isQuotientMap.eq_coinduced

instance t2Y (n : ℕ) : T2Space (Y P n) := by
  letI := (all_t2_cw P n).1
  exact (comparison P n).t2Space

end StableAdams.IteratedSmashPower
