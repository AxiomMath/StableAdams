module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Line classes

* `IsLine`: a class in `VectS X` of rank one everywhere;
* `isLine_mul`: rank-one classes are closed under the tensor product (`rankS_mul`).
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- A class of rank one everywhere. -/
def IsLine (L : VectS X) : Prop := ∀ x, rankS L x = 1

theorem isLine_mul {L M : VectS X} (hL : IsLine L) (hM : IsLine M) : IsLine (L * M) := fun x => by
  rw [rankS_mul, hL x, hM x]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
