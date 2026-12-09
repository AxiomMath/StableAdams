module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.EqualTransition
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.Tactic.Extensions
public import StableAdams.Topology.Sphere.Hemisphere.EquatorCircle
import all StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames

@[expose] public section

set_option backward.privateInPublic true

/-!
# Constant finite-unitary equivalence of parametric clutch classes

A fixed biunitary matrix may change the finite coordinates of a jointly
continuous unitary loop. The actual hemisphere frames compare the resulting
clutch projections, even when the two finite index types have different sizes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {m n : ℕ}

private def constantFullEquivalence {Y : Type} [TopologicalSpace Y]
    (R : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Rᴴ * R = 1) (hright : R * Rᴴ = 1) :
    ProjectionIso (fullFamily Y n) (fullFamily Y m) where
  hom _ := R
  continuous_hom := continuous_const
  adjoint_mul _ := by simpa only [fullFamily_apply] using hleft
  mul_adjoint _ := by simpa only [fullFamily_apply] using hright

private def constantEquivalenceUpperIso
    (U : C(X × CircleOne, UnitaryMatrices n))
    (R : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Rᴴ * R = 1) (hright : R * Rᴴ = 1) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback (parametricUpperInclusion X))
      ((fullFamily X m).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  ((parametricLoopSphereUpperIso U).trans
    (constantFullEquivalence R hleft hright)).ofEq rfl
      (by simp only [fullFamily_pullback])

private def constantEquivalenceLowerIso
    (U : C(X × CircleOne, UnitaryMatrices n))
    (R : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Rᴴ * R = 1) (hright : R * Rᴴ = 1) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback (parametricLowerInclusion X))
      ((fullFamily X m).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ((parametricLoopSphereLowerIso U).trans
    (constantFullEquivalence R hleft hright)).ofEq rfl
      (by simp only [fullFamily_pullback])

private def fullUpperSliceIso
    (V : C(X × CircleOne, UnitaryMatrices m)) :
    ProjectionIso
      ((parametricLoopSphereProjection V).pullback (parametricUpperInclusion X))
      ((fullFamily X m).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  (parametricLoopSphereUpperIso V).ofEq rfl
    (by simp only [fullFamily_pullback])

private def fullLowerSliceIso
    (V : C(X × CircleOne, UnitaryMatrices m)) :
    ProjectionIso
      ((parametricLoopSphereProjection V).pullback (parametricLowerInclusion X))
      ((fullFamily X m).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  (parametricLoopSphereLowerIso V).ofEq rfl
    (by simp only [fullFamily_pullback])

/-- A fixed full-unitary equivalence between the matrix indices preserves the
actual parametric clutch projection class. -/
theorem parametricLoopSphereProjection_constantEquivalence_toKZero
    (U : C(X × CircleOne, UnitaryMatrices n))
    (V : C(X × CircleOne, UnitaryMatrices m))
    (R : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Rᴴ * R = 1) (hright : R * Rᴴ = 1)
    (hV : ∀ p : X × CircleOne, (V p).1 = R * (U p).1 * Rᴴ) :
    (parametricLoopSphereProjection U).toKZero =
      (parametricLoopSphereProjection V).toKZero := by
  apply ProjectionIso.toKZero_eq_of_equalParametricTransitions
    (fullFamily X m)
    (constantEquivalenceUpperIso U R hleft hright)
    (constantEquivalenceLowerIso U R hleft hright)
    (fullUpperSliceIso V) (fullLowerSliceIso V)
  intro y
  let u := circleEquatorHomeomorph.symm y.2
  have hy : circleToEquator u = y.2 :=
    circleEquatorHomeomorph.apply_symm_apply y.2
  change
    (R * (parametricLoopSphereLowerIso U).hom (y.1, equatorToLower y.2)) *
      (R * (parametricLoopSphereUpperIso U).hom (y.1, equatorToUpper y.2))ᴴ =
    (parametricLoopSphereLowerIso V).hom (y.1, equatorToLower y.2) *
      ((parametricLoopSphereUpperIso V).hom (y.1, equatorToUpper y.2))ᴴ
  rw [← hy]
  change
    (R * (parametricLoopSphereLowerIso U).hom (y.1, circleToLower u)) *
      (R * (parametricLoopSphereUpperIso U).hom (y.1, circleToUpper u))ᴴ =
    (parametricLoopSphereLowerIso V).hom (y.1, circleToLower u) *
      ((parametricLoopSphereUpperIso V).hom (y.1, circleToUpper u))ᴴ
  calc
    _ = R * ((U (y.1, u)).1)ᴴ * Rᴴ := by
      rw [Matrix.conjTranspose_mul]
      calc
        _ = R * ((parametricLoopSphereLowerIso U).hom
              (y.1, circleToLower u) *
            ((parametricLoopSphereUpperIso U).hom
              (y.1, circleToUpper u))ᴴ) * Rᴴ := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [parametricLoopSphereTransition U]
    _ = ((V (y.1, u)).1)ᴴ := by
      rw [hV (y.1, u)]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = _ := (parametricLoopSphereTransition V y.1 u).symm

/-- The same constant coordinate equivalence preserves the clutch class when
the input transition is adjointed, as in the normalized hemisphere model. -/
theorem parametricLoopSphereProjection_adjoint_constantEquivalence_toKZero
    (U : C(X × CircleOne, UnitaryMatrices n))
    (V : C(X × CircleOne, UnitaryMatrices m))
    (R : Matrix (Fin m) (Fin n) ℂ)
    (hleft : Rᴴ * R = 1) (hright : R * Rᴴ = 1)
    (hV : ∀ p : X × CircleOne, (V p).1 = R * (U p).1 * Rᴴ) :
    (parametricLoopSphereProjection (parametricUnitaryAdjointLoop U)).toKZero =
      (parametricLoopSphereProjection (parametricUnitaryAdjointLoop V)).toKZero := by
  apply parametricLoopSphereProjection_constantEquivalence_toKZero
    (parametricUnitaryAdjointLoop U) (parametricUnitaryAdjointLoop V)
    R hleft hright
  intro p
  change (V p).1ᴴ = R * (U p).1ᴴ * Rᴴ
  rw [hV p]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
