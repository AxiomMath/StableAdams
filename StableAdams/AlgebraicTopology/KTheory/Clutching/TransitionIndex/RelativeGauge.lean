module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.HomotopyAlongContraction
public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Sphere.Hemisphere.ContractionToEquator
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.UnitaryExtension
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Based full unitary gauges for two parameterized hemisphere frame pairs

Two normalized upper frames differ by an automorphism of the common
projection over the upper hemisphere, and likewise for lower frames.
Their full unitary extensions are based at the chosen equator point,
so the literal hemisphere contractions give invertible loop homotopies
to the identity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The complex unit circle viewed in the exact upper hemisphere. -/
def complexCircleToUpper : C(Circle, Upper) :=
  equatorToUpper.comp (circleToEquator.comp complexCircleToCircleOne)

/-- The complex unit circle viewed in the exact lower hemisphere. -/
def complexCircleToLower : C(Circle, Lower) :=
  equatorToLower.comp (circleToEquator.comp complexCircleToCircleOne)

/-- Relative upper-hemisphere automorphism of the common projection. -/
def upperRelativeGauge
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  e₀.upper.symm.trans e₁.upper

/-- Relative lower-hemisphere automorphism of the same projection. -/
def lowerRelativeGauge
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  e₀.lower.symm.trans e₁.lower

/-- A normalized relative upper gauge is the identity full matrix at
its selected equator point. -/
theorem upperRelativeGauge_full_basepoint
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) (x : X) :
    (upperRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
      (x, equatorToUpper z) = 1 := by
  let R := Q.pullback (parametricEquatorSlice X z)
  change e₁.upper.hom (x, equatorToUpper z) *
    (e₀.upper.hom (x, equatorToUpper z))ᴴ + (1 - R x) = 1
  rw [e₀.upper_basepoint x, e₁.upper_basepoint x,
    R.conjTranspose_eq x, R.mul_self x]
  abel

/-- A normalized relative lower gauge has the same identity value. -/
theorem lowerRelativeGauge_full_basepoint
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) (x : X) :
    (lowerRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
      (x, equatorToLower z) = 1 := by
  let R := Q.pullback (parametricEquatorSlice X z)
  change e₁.lower.hom (x, equatorToLower z) *
    (e₀.lower.hom (x, equatorToLower z))ᴴ + (1 - R x) = 1
  rw [e₀.lower_basepoint x, e₁.lower_basepoint x,
    R.conjTranspose_eq x, R.mul_self x]
  abel

/-- The upper relative gauge restricted to the literal complex circle. -/
def upperGaugeLoop
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  (upperRelativeGauge Q z e₀ e₁).fullUnitaryMatrix.comp
    (productParameter (X := X) complexCircleToUpper)

/-- The lower relative gauge restricted to the same circle. -/
def lowerGaugeLoop
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  (lowerRelativeGauge Q z e₀ e₁).fullUnitaryMatrix.comp
    (productParameter (X := X) complexCircleToLower)

/-- Contract the upper relative gauge through pointwise unitary loops
to the identity loop. -/
def upperGaugeHomotopy
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    ContinuousMap.Homotopy (upperGaugeLoop Q z e₀ e₁)
      (ContinuousMap.const (X × Circle) 1) :=
  familyHomotopyAlongContraction
    (upperRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
    (equatorToUpper z) (1 : Matrix (Fin n) (Fin n) ℂ)
    (upperRelativeGauge_full_basepoint Q z e₀ e₁)
    complexCircleToUpper (upperContractToEquator z)

/-- Contract the lower relative gauge in the same way. -/
def lowerGaugeHomotopy
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    ContinuousMap.Homotopy (lowerGaugeLoop Q z e₀ e₁)
      (ContinuousMap.const (X × Circle) 1) :=
  familyHomotopyAlongContraction
    (lowerRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
    (equatorToLower z) (1 : Matrix (Fin n) (Fin n) ℂ)
    (lowerRelativeGauge_full_basepoint Q z e₀ e₁)
    complexCircleToLower (lowerContractToEquator z)

/-- Every matrix in the upper gauge homotopy is invertible. -/
theorem upperGaugeHomotopy_isUnit
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z)
    (t : unitInterval) (p : X × Circle) :
    IsUnit (upperGaugeHomotopy Q z e₀ e₁ (t, p)) := by
  exact familyHomotopyAlongContraction_property
    (upperRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
    (equatorToUpper z) (1 : Matrix (Fin n) (Fin n) ℂ)
    (upperRelativeGauge_full_basepoint Q z e₀ e₁)
    complexCircleToUpper (upperContractToEquator z)
    IsUnit (fun y => (upperRelativeGauge Q z e₀ e₁).fullUnitaryMatrix_isUnit y)
    t p

/-- Every matrix in the lower gauge homotopy is invertible. -/
theorem lowerGaugeHomotopy_isUnit
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z)
    (t : unitInterval) (p : X × Circle) :
    IsUnit (lowerGaugeHomotopy Q z e₀ e₁ (t, p)) := by
  exact familyHomotopyAlongContraction_property
    (lowerRelativeGauge Q z e₀ e₁).fullUnitaryMatrix
    (equatorToLower z) (1 : Matrix (Fin n) (Fin n) ℂ)
    (lowerRelativeGauge_full_basepoint Q z e₀ e₁)
    complexCircleToLower (lowerContractToEquator z)
    IsUnit (fun y => (lowerRelativeGauge Q z e₀ e₁).fullUnitaryMatrix_isUnit y)
    t p

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
