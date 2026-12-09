module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The predicate `PiToHomologyConnectivity R n` holds

The fields of `IsConnectedMap` / `IsHomConnected` are passed one by one to the theorem
`StableAdams.ConnectiveComplexKTheory.Connectivity.homConn_of_conn`; no field is reinterpreted.
-/

universe u

namespace StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity

/-- **`PiToHomologyConnectivity R n` holds**, for every commutative ring `R : Type u` and every `n`. -/
theorem piToHomologyConnectivity (R : Type u) [CommRing R] (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.BKCompleteness.PiToHomologyConnectivity R n := by
  intro K L _ _ a ha
  obtain ⟨hiso, hepi⟩ := homConn_of_conn (ModuleCat.of R R) a n
    ⟨ha.surjective_π₀, ha.injective_π₀, ha.bijective_π, ha.surjective_π⟩
  exact ⟨hiso, hepi⟩

end StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity
