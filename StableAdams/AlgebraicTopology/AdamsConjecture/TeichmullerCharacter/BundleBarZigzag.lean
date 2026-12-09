module

public import Mathlib.Analysis.Complex.Circle
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural Teichmüller bundle and bar zigzag

For `H = G, T` with `E_G = E^M G → B_G = B^M G` (`bundleEM G`, converted right action) and the
analytic `E_T → B_T` (`bundleET`, principal charts the actual local trivializations), the
zigzags
`L_b B_sing H ≅ L_b diag R_b B(*, H, *) ← L_b diag R_b B(E_H, H, *) → |B(E_H, H, *)| → B_H`
consist of weak homotopy equivalences, and every arrow commutes strictly with the actual maps
induced by `θ_T` and `Φ` (`homPhi θ_T`, whose base map is the actual `f = B^M θ_T`); the zigzag
therefore identifies `L_b B_sing θ_T` with `f`. The classifying zigzags (through
`|B(*, H, *)|`) are included as well, with their naturality for `Φ`.
-/

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite
open StableAdams.ArithmeticFractureSquare.BorelGroups

set_option linter.unusedSectionVars false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichBar

theorem closedHEP_one_discrete (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set G) :=
  (isBorelGroup_discrete G : IsBorelGroup.{0} G).closedHEP_one

theorem closedHEP_one_circle : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set Circle) :=
  (isBorelGroup_circle : IsBorelGroup.{0} Circle).closedHEP_one

theorem continuous_hom_discrete {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (θ : G →* Circle) : Continuous θ := continuous_of_discreteTopology

end StableAdams.ArithmeticFractureSquare.TeichBar
