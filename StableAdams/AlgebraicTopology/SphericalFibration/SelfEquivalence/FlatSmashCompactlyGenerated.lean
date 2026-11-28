module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.FlatSmashPowerObjects
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set TopologicalSpace Filter
noncomputable section
universe u

namespace StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash

variable (P : PSpace.{u})

instance cgQ (n : ℕ) : UCompactlyGeneratedSpace.{u} (Q P n) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quot _))

instance cgOb : UCompactlyGeneratedSpace.{u} (Ob P) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Σ n, Q P n))

end StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence
