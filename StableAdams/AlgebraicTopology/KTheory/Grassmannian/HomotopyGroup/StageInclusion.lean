module

public import StableAdams.Topology.Grassmannian.Infinite
import StableAdams.Tactic.Extensions

@[expose] public section

open Set Topology unitInterval StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

abbrev grassStage (n N : ℕ) : C(Grass n N,Ginf n) := ⟨_,Union.continuous_stg (padG n) N⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
