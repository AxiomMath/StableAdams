module

public import StableAdams.Topology.Circle.PeriodQuotient
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableOfKZeroEq
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Stable trivialization over the full-period interval

The finite-projection K₀ homotopy theorem gives equality with the constant
basepoint family on the compact contractible interval. The full-stabilizer
criterion upgrades that equality to a continuous finite partial isometry.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open Set

private instance : ContractibleSpace PeriodInterval :=
  (convex_Icc (0 : ℝ) (2 * Real.pi)).contractibleSpace
    ⟨0, periodStart.property⟩

/-- Restrict a circle projection family along the full-period map. -/
def intervalProjection {n : ℕ} (p : ProjectionFamily Circle (Fin n)) :
    ProjectionFamily PeriodInterval (Fin n) :=
  ProjectionFamily.pullback fullPeriodExp p

/-- Its constant value at the start of the period. -/
def intervalBaseConstant {n : ℕ} (p : ProjectionFamily Circle (Fin n)) :
    ProjectionFamily PeriodInterval (Fin n) :=
  ProjectionFamily.pullback
    (ContinuousMap.const PeriodInterval periodStart) (intervalProjection p)

@[simp] theorem intervalProjection_apply {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) (t : PeriodInterval) :
    intervalProjection p t = p (fullPeriodExp t) := rfl

@[simp] theorem intervalBaseConstant_apply {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) (t : PeriodInterval) :
    intervalBaseConstant p t = p (1 : Circle) := by
  simp [intervalBaseConstant, intervalProjection]

/-- The two actual interval families represent the same K₀ class. -/
theorem intervalProjection_toKZero_eq_constant {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    (intervalProjection p).toKZero = (intervalBaseConstant p).toKZero := by
  have hconst : (intervalBaseConstant p).toKZero =
      KZeroSpace.constant PeriodInterval
        (KZeroSpace.pointEval periodStart (intervalProjection p).toKZero) := by
    rw [intervalBaseConstant, ProjectionFamily.toKZero_pullback,
      KZeroSpace.map_const]
    rfl
  have h := DFunLike.congr_fun
    (KZeroSpace.constant_pointEval_of_contractible periodStart)
      (intervalProjection p).toKZero
  change KZeroSpace.constant PeriodInterval
    (KZeroSpace.pointEval periodStart (intervalProjection p).toKZero) =
      (intervalProjection p).toKZero at h
  exact h.symm.trans hconst.symm

/-- A finite stabilized partial isometry from the interval family to its
constant basepoint value. -/
theorem circleInterval_stableIso {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso
        ((intervalProjection p).blockDirectSum (fullFamily PeriodInterval k))
        ((intervalBaseConstant p).blockDirectSum (fullFamily PeriodInterval k))) :=
  stableProjectionIso_of_toKZero_eq
    (intervalProjection p) (intervalBaseConstant p)
    (intervalProjection_toKZero_eq_constant p)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
