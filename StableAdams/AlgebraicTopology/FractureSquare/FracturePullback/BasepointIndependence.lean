module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Basepoint change in a simply connected space

`basepointChange_indep`: in a simply connected space, basepoint change on homotopy groups does not
depend on the path.
-/

open CategoryTheory TensorProduct
 StableAdams.ArithmeticFractureSquare.Serre
 StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- **Basepoint change is path independent in a simply connected space.** -/
theorem basepointChange_indep {X : Type v} [TopologicalSpace X] [SimplyConnectedSpace X]
    {x y : X} (δ₁ δ₂ : Path x y) (n : ℕ) : basepointChange δ₁ n = basepointChange δ₂ n :=
  basepointChange_congr (SimplyConnectedSpace.paths_homotopic δ₁ δ₂)

end StableAdams.ArithmeticFractureSquare.ModP
