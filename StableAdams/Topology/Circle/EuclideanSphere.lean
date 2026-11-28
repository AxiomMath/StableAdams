module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The literal Euclidean one-sphere is the complex unit circle

The equator transition is parameterized by the unit sphere in two real
Euclidean coordinates. This homeomorphism identifies that literal sphere
with Mathlib's complex `Circle`, allowing exponential-cover winding arguments
without changing the transition's source.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- The standard real-linear isometry from the complex plane to two-coordinate
Euclidean space. -/
private def complexToPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The complex unit circle and the literal equatorial one-sphere are
homeomorphic by the standard real-linear isometry. -/
def complexCircleToCircleOne : Circle ≃ₜ CircleOne where
  toFun z := ⟨complexToPlane z, mem_sphere_zero_iff_norm.mpr (by
    rw [complexToPlane.norm_map]
    exact Circle.norm_coe z)⟩
  invFun s := ⟨complexToPlane.symm s.1,
    mem_sphere_zero_iff_norm.mpr (by
      rw [complexToPlane.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp s.2)⟩
  left_inv z := by
    apply Subtype.ext
    exact complexToPlane.symm_apply_apply _
  right_inv s := by
    apply Subtype.ext
    exact complexToPlane.apply_symm_apply _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact complexToPlane.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact complexToPlane.symm.continuous.comp continuous_subtype_val

/-- Pull a literal one-sphere loop back to the complex circle. -/
def circleOneLoopToComplexCircle {X : Type*} [TopologicalSpace X]
    (f : C(CircleOne, X)) : C(Circle, X) :=
  f.comp ⟨complexCircleToCircleOne, complexCircleToCircleOne.continuous⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
