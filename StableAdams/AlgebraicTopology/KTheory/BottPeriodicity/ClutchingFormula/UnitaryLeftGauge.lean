module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopDifferenceExtension
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.EqualTransition
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HomotopicTransitions
public import StableAdams.Topology.Sphere.Hemisphere.EquatorCircle
import all StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames

@[expose] public section

set_option backward.privateInPublic true

/-!
# Parameter-dependent unitary left gauges of the actual clutch transition

A unitary depending only on the external parameter can be removed from the
left of an equator transition by changing the lower hemisphere frame.  The
argument compares actual projection families and their finite frames.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {n : ℕ}

/-- Multiply a joint unitary loop by a unitary depending only on its external
parameter. -/
def parametricUnitaryLeftParameterMul
    (R : C(X, UnitaryMatrices n))
    (U : C(X × CircleOne, UnitaryMatrices n)) :
    C(X × CircleOne, UnitaryMatrices n) := by
  refine ⟨fun p => UnitaryMatrices.mul (R p.1) (U p), ?_⟩
  exact (UnitaryMatrices.continuous_mul n).comp
    ((R.continuous.comp continuous_fst).prodMk U.continuous)

/-- The adjoint lower-hemisphere gauge pulled back from the parameter. -/
private def lowerParameterGauge
    (R : C(X, UnitaryMatrices n)) :
    C(X × Lower, UnitaryMatrices n) := by
  refine ⟨fun p => UnitaryMatrices.adjoint (R p.1), ?_⟩
  exact (UnitaryMatrices.continuous_adjoint n).comp
    (R.continuous.comp continuous_fst)

private def upperFullSliceIso
    (U : C(X × CircleOne, UnitaryMatrices n)) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback (parametricUpperInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  (parametricLoopSphereUpperIso U).ofEq rfl
    (by simp only [fullFamily_pullback])

private def lowerFullSliceIso
    (U : C(X × CircleOne, UnitaryMatrices n)) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback (parametricLowerInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  (parametricLoopSphereLowerIso U).ofEq rfl
    (by simp only [fullFamily_pullback])

private def lowerGaugeFullSliceIso
    (R : C(X, UnitaryMatrices n))
    (U : C(X × CircleOne, UnitaryMatrices n)) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback (parametricLowerInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ((parametricLoopSphereLowerIso U).trans
    (UnitaryMatrices.toFullProjectionIso (lowerParameterGauge R))).ofEq rfl
      (by simp only [fullFamily_pullback])

omit [CompactSpace X] in
/-- A parameter-dependent unitary factor on the left of an actual equator
transition preserves its adjointed clutch projection K₀ class. -/
theorem parametricLoopSphereProjection_adjoint_leftParameterUnitary_toKZero
    (R : C(X, UnitaryMatrices n))
    (U : C(X × CircleOne, UnitaryMatrices n)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (parametricUnitaryLeftParameterMul R U))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop U)).toKZero := by
  apply ProjectionIso.toKZero_eq_of_equalParametricTransitions
    (fullFamily X n)
    (upperFullSliceIso (parametricUnitaryAdjointLoop
      (parametricUnitaryLeftParameterMul R U)))
    (lowerGaugeFullSliceIso R (parametricUnitaryAdjointLoop
      (parametricUnitaryLeftParameterMul R U)))
    (upperFullSliceIso (parametricUnitaryAdjointLoop U))
    (lowerFullSliceIso (parametricUnitaryAdjointLoop U))
  intro y
  let u := circleEquatorHomeomorph.symm y.2
  have hy : circleToEquator u = y.2 :=
    circleEquatorHomeomorph.apply_symm_apply y.2
  change
    ((R y.1).1ᴴ *
      (parametricLoopSphereLowerIso (parametricUnitaryAdjointLoop
        (parametricUnitaryLeftParameterMul R U))).hom
          (y.1, equatorToLower y.2)) *
      ((parametricLoopSphereUpperIso (parametricUnitaryAdjointLoop
        (parametricUnitaryLeftParameterMul R U))).hom
          (y.1, equatorToUpper y.2))ᴴ =
    (parametricLoopSphereLowerIso (parametricUnitaryAdjointLoop U)).hom
        (y.1, equatorToLower y.2) *
      ((parametricLoopSphereUpperIso (parametricUnitaryAdjointLoop U)).hom
        (y.1, equatorToUpper y.2))ᴴ
  rw [← hy]
  change
    ((R y.1).1ᴴ *
      (parametricLoopSphereLowerIso (parametricUnitaryAdjointLoop
        (parametricUnitaryLeftParameterMul R U))).hom
          (y.1, circleToLower u)) *
      ((parametricLoopSphereUpperIso (parametricUnitaryAdjointLoop
        (parametricUnitaryLeftParameterMul R U))).hom
          (y.1, circleToUpper u))ᴴ =
    (parametricLoopSphereLowerIso (parametricUnitaryAdjointLoop U)).hom
        (y.1, circleToLower u) *
      ((parametricLoopSphereUpperIso (parametricUnitaryAdjointLoop U)).hom
        (y.1, circleToUpper u))ᴴ
  rw [Matrix.mul_assoc,
    parametricLoopSphereTransition_realizes,
    parametricLoopSphereTransition_realizes]
  change (R y.1).1ᴴ * ((R y.1).1 * (U (y.1, u)).1) = (U (y.1, u)).1
  rw [← Matrix.mul_assoc, (R y.1).2.1, Matrix.one_mul]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
