module

public import StableAdams.AlgebraicTopology.KTheory.Sphere.Circle.IntervalTrivialization
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.Circle.PeriodicDescent
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.Basic
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable triviality of finite complex projection families on the circle

The checked contractible-interval K₀ theorem supplies a finite partial
isometry after full stabilization. Endpoint correction and quotient descent
turn it into an isomorphism of actual circle projection families.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Matrix
open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- The constant circle family at the identity basepoint. -/
def circleBaseConstant {n : ℕ} (p : ProjectionFamily Circle (Fin n)) :
    ProjectionFamily Circle (Fin n) :=
  ProjectionFamily.pullback (ContinuousMap.const Circle (1 : Circle)) p

@[simp] theorem circleBaseConstant_apply {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) (z : Circle) :
    circleBaseConstant p z = p 1 := rfl

/-- The stabilized interval family is the pullback of the corresponding
stabilized circle family. -/
theorem intervalStabilized_eq_pullback {n k : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    (intervalProjection p).blockDirectSum (fullFamily PeriodInterval k) =
      ProjectionFamily.pullback fullPeriodExp
        (p.blockDirectSum (fullFamily Circle k)) := by
  rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  rfl

/-- The stabilized constant interval family is likewise the pullback of
the stabilized constant circle family. -/
theorem intervalConstantStabilized_eq_pullback {n k : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    (intervalBaseConstant p).blockDirectSum (fullFamily PeriodInterval k) =
      ProjectionFamily.pullback fullPeriodExp
        ((circleBaseConstant p).blockDirectSum (fullFamily Circle k)) := by
  rw [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback]
  congr 1
  apply ProjectionFamily.ext
  intro t
  simp only [ProjectionFamily.pullback_apply, intervalBaseConstant_apply,
    circleBaseConstant_apply]

/-- Every finite complex projection family on the circle becomes isomorphic
to its constant basepoint family after one full finite stabilization. -/
theorem circle_stableProjectionIso_constant {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso (p.blockDirectSum (fullFamily Circle k))
        ((circleBaseConstant p).blockDirectSum (fullFamily Circle k))) := by
  obtain ⟨k, ⟨e⟩⟩ := circleInterval_stableIso p
  let P := p.blockDirectSum (fullFamily Circle k)
  let Q := (circleBaseConstant p).blockDirectSum (fullFamily Circle k)
  have hP : ProjectionFamily.pullback fullPeriodExp P =
      (intervalProjection p).blockDirectSum (fullFamily PeriodInterval k) :=
    (intervalStabilized_eq_pullback p).symm
  have hQ : ProjectionFamily.pullback fullPeriodExp Q =
      (intervalBaseConstant p).blockDirectSum (fullFamily PeriodInterval k) :=
    (intervalConstantStabilized_eq_pullback p).symm
  let ePull : ProjectionIso (ProjectionFamily.pullback fullPeriodExp P)
      (ProjectionFamily.pullback fullPeriodExp Q) := by
    rw [hP, hQ]
    exact e
  have hQconst : ∀ z : Circle, Q z = Q 1 := by
    intro z
    simp only [Q, ProjectionFamily.blockDirectSum_apply,
      circleBaseConstant_apply, fullFamily_apply]
  have hPQ : P 1 = Q 1 := by
    simp only [P, Q, ProjectionFamily.blockDirectSum_apply,
      circleBaseConstant_apply, fullFamily_apply]
  exact ⟨k, circleProjectionIso_of_interval P Q hQconst hPQ ePull⟩

/-- Every finite circle projection family has the K₀ class of its constant
basepoint family. -/
theorem circleProjection_toKZero_eq_baseConstant {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    p.toKZero = (circleBaseConstant p).toKZero := by
  obtain ⟨k, ⟨e⟩⟩ := circle_stableProjectionIso_constant p
  have he : p.toKZero + (fullFamily Circle k).toKZero =
      (circleBaseConstant p).toKZero + (fullFamily Circle k).toKZero := by
    simpa only [ProjectionFamily.toKZero_blockDirectSum] using e.toKZero_eq
  exact add_right_cancel he

/-- Every finite circle projection family has a constant K₀ class with the
same value at the identity basepoint. -/
theorem circleProjection_toKZero_eq_constant {n : ℕ}
    (p : ProjectionFamily Circle (Fin n)) :
    p.toKZero = KZeroSpace.constant Circle
      (KZeroSpace.pointEval (1 : Circle) p.toKZero) := by
  calc
    p.toKZero = (circleBaseConstant p).toKZero :=
      circleProjection_toKZero_eq_baseConstant p
    _ = KZeroSpace.constant Circle
        (KZeroSpace.pointEval (1 : Circle) p.toKZero) := by
          rw [circleBaseConstant, ProjectionFamily.toKZero_pullback]
          exact StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.KZeroSpace.map_const
            (1 : Circle) p.toKZero

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
