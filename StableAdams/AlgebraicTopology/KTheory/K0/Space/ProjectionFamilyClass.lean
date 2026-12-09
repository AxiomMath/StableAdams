module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.Basic
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.MatrixSection
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
Projection families give cycles in the projection-model Grothendieck group.
This is a concrete bridge between the geometric presentation and the
coefficient-ring presentation. It uses no Serre–Swan theorem.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace ProjectionFamily

/-- The continuous-function matrix of a finite projection family is a K₀
cycle. -/
noncomputable def toCycle {n : ℕ} (p : ProjectionFamily X (Fin n)) : KTheory.Cycle C(X, ℂ) :=
  ⟨n, p.toMatrixSection, p.isStarProjection_toMatrixSection⟩

/-- The class of a finite projection family in projection-model K₀. -/
noncomputable def toKZero {n : ℕ} (p : ProjectionFamily X (Fin n)) : KZeroSpace X :=
  KZero.mk p.toCycle

@[simp]
theorem toCycle_proj {n : ℕ} (p : ProjectionFamily X (Fin n)) :
    p.toCycle.proj = p.toMatrixSection := rfl

/-- The geometric and coefficient-ring pullbacks agree on K₀ classes of
projection families. -/
theorem toKZero_pullback {n : ℕ} (f : C(Y, X))
    (p : ProjectionFamily X (Fin n)) :
    (pullback f p).toKZero = KZeroSpace.map f p.toKZero := by
  change KZero.mk (pullback f p).toCycle =
    KZero.map (KTheory.pullbackCoeffHom f) (KZero.mk p.toCycle)
  rw [KZero.map_mk]
  rfl

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
