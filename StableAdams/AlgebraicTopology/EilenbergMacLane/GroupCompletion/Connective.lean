module

public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spectrum of a discrete Γ-space is connective

For every commutative monoid `M : Type`, the spectrum `(MonoidGamma.gammaSpace M).nabla` of its
special discrete Γ-space (`MonoidGamma.isSpecial`) has vanishing stable homotopy groups in every
negative degree (**`isZero_stableHomotopyGroup_monoidGamma`**, by
`isZero_stableHomotopyGroup_nabla_of_isSpecial`).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.ConnectiveComplexKTheory.GammaConnectivity

/-- **`π_q(H M) = 0` for `q < 0`**, for every commutative monoid `M : Type`. -/
theorem isZero_stableHomotopyGroup_monoidGamma (M : Type) [AddCommMonoid M] (q : ℤ) (hq : q < 0) :
    IsZero ((MonoidGamma.gammaSpace M).nabla.stableHomotopyGroup q) :=
  isZero_stableHomotopyGroup_nabla_of_isSpecial _ (MonoidGamma.isSpecial M) q hq

end StableAdams.ConnectiveComplexKTheory.HZ
