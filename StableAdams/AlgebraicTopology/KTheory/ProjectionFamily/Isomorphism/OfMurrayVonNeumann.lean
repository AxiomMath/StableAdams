module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Direct Bott nontriviality in the projection monoid

The rectangular criterion for projection cycles also works in reverse:
a rectangular equivalence of continuous-function projection matrices evaluates
to a continuous family of partial isometries. Thus equality in the stable
zero-padded projection monoid is exactly direct isomorphism of projection
families. The winding obstruction separates the Bott and trivial-line
monoid classes. Grothendieck K₀ may identify further classes after adding an
arbitrary projection, so this file makes no K₀ nontriviality assertion.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix
open KTheory

variable {X : Type*} [TopologicalSpace X]
variable {m n : ℕ}
variable {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}

namespace ProjectionIso

/-- A rectangular cycle equivalence over continuous functions gives an actual
continuous isomorphism between the underlying projection families. -/
theorem nonempty_of_rectMvN (h : Cycle.RectMvN p.toCycle q.toCycle) :
    Nonempty (ProjectionIso p q) := by
  obtain ⟨v, hv₁, hv₂⟩ := h
  refine ⟨⟨fun x => rectangularEval x v, ?_, ?_, ?_⟩⟩
  · refine continuous_matrix fun i j => ?_
    change Continuous (fun x : X => v i j x)
    exact (v i j).continuous
  · intro x
    have h := congrArg (rectangularEval x) hv₁
    change rectangularEval x (vᴴ * v) = rectangularEval x p.toMatrixSection at h
    rw [rectangularEval_mul, rectangularEval_conjTranspose] at h
    have hp : rectangularEval x p.toMatrixSection = p x :=
      ProjectionFamily.matrixEval_toMatrixSection p x
    exact h.trans hp
  · intro x
    have h := congrArg (rectangularEval x) hv₂
    change rectangularEval x (v * vᴴ) = rectangularEval x q.toMatrixSection at h
    rw [rectangularEval_mul, rectangularEval_conjTranspose] at h
    have hq : rectangularEval x q.toMatrixSection = q x :=
      ProjectionFamily.matrixEval_toMatrixSection q x
    exact h.trans hq

end ProjectionIso

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
