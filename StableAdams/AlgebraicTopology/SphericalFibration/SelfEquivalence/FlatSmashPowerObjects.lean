module

public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash

variable (P : PSpace.{u})

abbrev Ob := Σ n, Q P n

variable [T2Space P.X] [CWComplex (univ : Set P.X)]

end StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence
