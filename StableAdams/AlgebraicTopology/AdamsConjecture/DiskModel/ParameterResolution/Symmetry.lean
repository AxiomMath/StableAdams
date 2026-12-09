module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.GroupAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The permutation of a symmetry label

* `ParSig A`: the permutation of a symmetry label is the block swap `blockSwap i j`, exchanging the
  two blocks — a property of the data `D`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {D : GradedTopData} (A : ParAct D)

/-- The permutation of a symmetry label is the block swap. -/
structure ParSig : Prop where
  ρ_sig : ∀ i j (x : D.X i) (y : D.X j), A.ρ (i + j) (D.sig i j x y) = blockSwap i j

end StableAdams.ArithmeticFractureSquare.Coherent
