module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.FullStabilizer
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full trivial projection as an actual finite projection family

This matches the `Cycle.full` stabilizer used in the checked K₀ equality
criterion exactly, including its finite matrix size.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X]

/-- The full identity projection family matching `Cycle.full`. -/
def fullFamily (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ProjectionFamily X (Fin n) :=
  ProjectionFamily.ofMatrixSection (Cycle.full (X := X) n).proj
    (Cycle.full (X := X) n).isProj

/-- Its projection-cycle is precisely the checked full stabilizer. -/
theorem fullFamily_toCycle (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (fullFamily X n).toCycle = Cycle.full (X := X) n := by
  apply Cycle.eq_of_proj_eq
  exact ProjectionFamily.toMatrixSection_ofMatrixSection _ _

/-- Every value of the full family is the identity matrix. -/
theorem fullFamily_apply (X : Type*) [TopologicalSpace X] (n : ℕ) (x : X) :
    fullFamily X n x = 1 := by
  change matrixEval x (1 : Matrix (Fin n) (Fin n) C(X, ℂ)) = 1
  unfold matrixEval
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The full family remains the same under any space pullback. -/
theorem fullFamily_pullback {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, X)) (n : ℕ) :
    ProjectionFamily.pullback f (fullFamily X n) = fullFamily Y n := by
  apply ProjectionFamily.ext
  intro y
  simp only [ProjectionFamily.pullback_apply, fullFamily_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
