module

public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.Topology.CWComplex.Classical.IteratedSmashPower
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topology of the actual flat sphere quotients

Let `P` be a pointed Hausdorff CW space (universe `0`) and
`Q_n = StableAdams.ArithmeticFractureSquare.CWFlatSmash.Q P n` its actual flat quotients.

* `cgQ`: `Q_n` is compactly generated, by transport along the homeomorphism
  `StableAdams.IteratedSmashPower.comparison`;
* `t2Q`: `Q_n` is Hausdorff (`all_t2_cw`).
-/

open CategoryTheory MonoidalCategory Topology Set

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.EvenSphere

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash
open StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence

variable (P : PSpace.{0}) [T2Space P.X] [CWComplex (univ : Set P.X)]

instance cgQ (n : ℕ) : UCompactlyGeneratedSpace.{0} (Q P n) :=
  uCompactlyGeneratedSpace_of_coinduced (StableAdams.IteratedSmashPower.comparison P n).symm.continuous
    (StableAdams.IteratedSmashPower.comparison P n).symm.isQuotientMap.eq_coinduced

instance t2Q (n : ℕ) : T2Space (Q P n) := (all_t2_cw P n).1

variable (r : ℕ)

end StableAdams.ConnectiveComplexKTheory.EvenSphere
