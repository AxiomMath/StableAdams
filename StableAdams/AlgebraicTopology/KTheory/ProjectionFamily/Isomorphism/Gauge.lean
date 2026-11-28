module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.UnitaryExtension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebra of full unitary projection gauges

An isomorphism of finite projection families is supported on its source
and target projections. Its full unitary extension acts on the original
partial-isometry frame, fixes the common complement, and respects
composition and adjoints.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {p q : ProjectionFamily X (Fin n)}

/-- A partial-isometry frame is supported on its source projection. -/
theorem hom_mul_source (e : ProjectionIso p q) (x : X) :
    e.hom x * p x = e.hom x :=
  Cofiber.rectangular_mul_sourceProjection (e.hom x) (p x)
    (p.isStarProjection x) (e.adjoint_mul x)

/-- A partial-isometry frame is supported on its target projection. -/
theorem target_mul_hom (e : ProjectionIso p q) (x : X) :
    q x * e.hom x = e.hom x :=
  Cofiber.targetProjection_mul_rectangular (e.hom x) (q x)
    (q.isStarProjection x) (e.mul_adjoint x)

/-- The relative full unitary gauge carries one frame to another frame
with the same source and target projections. -/
theorem relative_fullUnitary_mul_hom
    (e f : ProjectionIso p q) (x : X) :
    (e.symm.trans f).fullUnitaryMatrix x * e.hom x = f.hom x := by
  have hcomp : (1 - q x) * e.hom x = 0 := by
    rw [sub_mul, one_mul, target_mul_hom e x, sub_self]
  change (f.hom x * (e.hom x)ᴴ + (1 - q x)) * e.hom x = f.hom x
  rw [add_mul, Matrix.mul_assoc, e.adjoint_mul, hom_mul_source f x,
    hcomp, add_zero]

/-- The full unitary extension fixes the complement of its projection. -/
theorem fullUnitaryMatrix_mul_complement
    {r : ProjectionFamily X (Fin n)} (e : ProjectionIso r r) (x : X) :
    e.fullUnitaryMatrix x * (1 - r x) = 1 - r x := by
  have hcomp : e.hom x * (1 - r x) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hom_mul_source e x, sub_self]
  have hcompid : (1 - r x) * (1 - r x) = 1 - r x :=
    (r.isStarProjection x).one_sub.isIdempotentElem.eq
  change (e.hom x + (1 - r x)) * (1 - r x) = 1 - r x
  rw [add_mul, hcomp, hcompid, zero_add]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
