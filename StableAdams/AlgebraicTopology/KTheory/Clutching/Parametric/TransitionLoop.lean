module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.HemisphereFrames
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.UnitaryExtension
public import StableAdams.Topology.Circle.EuclideanSphere
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A genuine matrix transition for a compact family of sphere projections

The two closed-hemisphere comparisons of a finite projection over
`X × SphereTwo` have the same slice projection over `X`. On the common
equator their change of frame is an automorphism of that projection.
Adding the identity on its complement turns this into a continuous
pointwise-invertible matrix loop of the original finite size.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable


/-- The common equator of a parameterized two-sphere. -/
def parametricEquatorInclusion (X : Type*) [TopologicalSpace X] :
    C(X × Equator, X × SphereTwo) :=
  ⟨fun p => (p.1, p.2.1),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

/-- The equator viewed from the upper hemisphere. -/
def parametricEquatorToUpper (X : Type*) [TopologicalSpace X] :
    C(X × Equator, X × Upper) :=
  ⟨fun p => (p.1, equatorToUpper p.2),
    continuous_fst.prodMk (equatorToUpper.continuous.comp continuous_snd)⟩

/-- The equator viewed from the lower hemisphere. -/
def parametricEquatorToLower (X : Type*) [TopologicalSpace X] :
    C(X × Equator, X × Lower) :=
  ⟨fun p => (p.1, equatorToLower p.2),
    continuous_fst.prodMk (equatorToLower.continuous.comp continuous_snd)⟩

/-- The exact sphere projection restricted to the parameterized equator. -/
def parametricEquatorRestriction {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) :
    ProjectionFamily (X × Equator) (Fin n) :=
  Q.pullback (parametricEquatorInclusion X)

/-- The one common parameter projection, constant along the equator. -/
def parametricEquatorSliceRestriction {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ProjectionFamily (X × Equator) (Fin n) :=
  (Q.pullback (parametricEquatorSlice X z)).pullback
    (ProjectionFamily.parameterFirst (X := X) (Y := Equator))

/-- Restrict an upper hemisphere frame to the common equator. -/
def upperEquatorFrame {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))) :
    ProjectionIso (parametricEquatorRestriction Q)
      (parametricEquatorSliceRestriction Q z) where
  hom p := e.hom (p.1, equatorToUpper p.2)
  continuous_hom := e.continuous_hom.comp (parametricEquatorToUpper X).continuous
  adjoint_mul p := by
    simpa [parametricEquatorRestriction, parametricEquatorInclusion,
      ProjectionFamily.pullback_apply, parametricUpperInclusion, upperInclusion,
      equatorToUpper, parametricEquatorToUpper] using e.adjoint_mul (p.1, equatorToUpper p.2)
  mul_adjoint p := by
    simpa [parametricEquatorSliceRestriction, parametricEquatorSlice,
      ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
      parametricEquatorToUpper] using e.mul_adjoint (p.1, equatorToUpper p.2)

/-- Restrict a lower hemisphere frame to the same common equator. -/
def lowerEquatorFrame {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) :
    ProjectionIso (parametricEquatorRestriction Q)
      (parametricEquatorSliceRestriction Q z) where
  hom p := e.hom (p.1, equatorToLower p.2)
  continuous_hom := e.continuous_hom.comp (parametricEquatorToLower X).continuous
  adjoint_mul p := by
    simpa [parametricEquatorRestriction, parametricEquatorInclusion,
      ProjectionFamily.pullback_apply, parametricLowerInclusion, lowerInclusion,
      equatorToLower, parametricEquatorToLower] using e.adjoint_mul (p.1, equatorToLower p.2)
  mul_adjoint p := by
    simpa [parametricEquatorSliceRestriction, parametricEquatorSlice,
      ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
      parametricEquatorToLower] using e.mul_adjoint (p.1, equatorToLower p.2)

/-- The two partial-isometry frames determine an automorphism of the
common slice projection on the parameterized equator. -/
def parametricEquatorTransition {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (eU : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (eL : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) :
    ProjectionIso (parametricEquatorSliceRestriction Q z)
      (parametricEquatorSliceRestriction Q z) :=
  (upperEquatorFrame Q z eU).symm.trans (lowerEquatorFrame Q z eL)

/-- The complex unit circle follows the literal two-sphere equator. -/
def parametricComplexCircleToEquator (X : Type*) [TopologicalSpace X] :
    C(X × Circle, X × Equator) :=
  ⟨fun p => (p.1, circleToEquator (complexCircleToCircleOne p.2)),
    continuous_fst.prodMk
      (circleToEquator.continuous.comp
        (complexCircleToCircleOne.continuous.comp continuous_snd))⟩

/-- A continuous full matrix loop obtained from the actual parameterized
hemisphere change of frames. -/
def parametricFullTransitionMatrix {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (eU : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (eL : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) :
    C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  (parametricEquatorTransition Q z eU eL).fullUnitaryMatrix.comp
    (parametricComplexCircleToEquator X)

/-- The actual full transition is invertible at every parameter and
circle point, even when the projection rank varies across `X`. -/
theorem parametricFullTransitionMatrix_isUnit
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (eU : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (eL : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))))
    (p : X × Circle) :
    IsUnit (parametricFullTransitionMatrix Q z eU eL p) :=
  (parametricEquatorTransition Q z eU eL).fullUnitaryMatrix_isUnit
    (parametricComplexCircleToEquator X p)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
