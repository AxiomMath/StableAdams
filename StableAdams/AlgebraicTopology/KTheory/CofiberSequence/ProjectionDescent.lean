module

public import StableAdams.Topology.Homotopy.MappingCone.Collapse
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Descending a cone projection that is constant on its base

The base-collapsed quotient of a mapping cone is the suspension of its
attaching source. A finite projection family constant on the embedded base
descends through this quotient as an actual finite projection family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A projection family constant on the base of a mapping cone is pulled
back from the actual suspension collapse map. -/
theorem projectionFamily_descend_of_base_constant {n : ℕ}
    (f : C(X, Y)) [Nonempty X]
    (P : ProjectionFamily (Space f) (Fin n))
    (hbase : ∀ y y' : Y, P (base f y) = P (base f y')) :
    ∃ Q : ProjectionFamily (Suspension X) (Fin n),
      ProjectionFamily.pullback (collapse f) Q = P := by
  have hrel : ∀ a b : Space f, BaseQuotient.Rel f a b → P a = P b := by
    rintro a b ⟨y, y', rfl, rfl⟩
    exact (hbase y y')
  let E : ProjectionFamily (BaseQuotient.Space f) (Fin n) :=
    ⟨Quot.lift P hrel, continuous_quot_lift hrel P.continuous,
      by
        intro z
        induction z using Quot.inductionOn with
        | _ z => exact P.isStarProjection z⟩
  let Q : ProjectionFamily (Suspension X) (Fin n) :=
    ProjectionFamily.pullback (BaseQuotient.fromSuspension f) E
  refine ⟨Q, ?_⟩
  apply ProjectionFamily.ext
  intro z
  have hfactor : BaseQuotient.fromSuspension f (collapse f z) =
      BaseQuotient.projection f z := by
    rw [← BaseQuotient.toSuspension_projection f z,
      BaseQuotient.fromSuspension_toSuspension]
  change E (BaseQuotient.fromSuspension f (collapse f z)) = P z
  rw [hfactor]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
