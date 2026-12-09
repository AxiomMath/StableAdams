module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Reindex
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas

@[expose] public section

/-!
# K₀ invariance under finite projection reindexing

Relabelling both matrix axes of a finite Hermitian projection family
preserves its actual projection-cycle Grothendieck class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

namespace ProjectionFamily

/-- A simultaneous finite matrix-axis reindexing does not change the
projection-cycle K₀ class. -/
theorem toKZero_reindex_fin {X : Type*} [TopologicalSpace X]
    {m n : ℕ} (P : ProjectionFamily X (Fin n)) (e : Fin m ≃ Fin n) :
    P.toKZero = (Cofiber.ProjectionFamily.reindex P e).toKZero := by
  have hsection : P.toMatrixSection.submatrix e e =
      (Cofiber.ProjectionFamily.reindex P e).toMatrixSection := by
    ext i j x
    rfl
  exact KZero.mk_eq_mk_of_rel
    (Cycle.rel_reindex_eq P.isStarProjection_toMatrixSection
      (Cofiber.ProjectionFamily.reindex P e).isStarProjection_toMatrixSection
      e hsection)

end ProjectionFamily
end StableAdams.SphereKTheory.ComplexTopologicalKTheory
