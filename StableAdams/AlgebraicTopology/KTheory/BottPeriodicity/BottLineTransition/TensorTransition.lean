module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Exact transition of the positive external Bott projection

For an arbitrary finite projection P, the actual hemisphere frames of
P tensor the Bott line have full equatorial transition wQ₀ + (1-Q₀),
where Q₀ is the genuine projection at the positive unit equator anchor.
The result is an equality of the concrete matrix loop used by the
parameterized spectral index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

private theorem tensorMatrix_smul_right {m m' k k' : ℕ}
    (A : Matrix (Fin m) (Fin m') ℂ)
    (B : Matrix (Fin k) (Fin k') ℂ) (w : ℂ) :
    tensorMatrix A (w • B) = w • tensorMatrix A B := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [tensorMatrix, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The actual positive Bott tensor hemisphere transition is the positive
projection loop at every parameter and complex equator point. -/
theorem positiveBottTensorFullTransition_apply
    (P : ProjectionFamily X (Fin n)) (x : X) (w : Circle) :
    parametricFullTransitionMatrix (positiveBottTensorFamily P)
        positiveBottAnchor (positiveBottTensorUpperIso P)
        (positiveBottTensorLowerIso P) (x, w) =
      (w : ℂ) • (((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)) x) +
      (1 - (((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)) x)) := by
  let R := (positiveBottTensorFamily P).pullback
    (parametricEquatorSlice X positiveBottAnchor)
  change (positiveBottTensorLowerIso P).hom
      (x, equatorToLower (circleToEquator (complexCircleToCircleOne w))) *
    ((positiveBottTensorUpperIso P).hom
      (x, equatorToUpper (circleToEquator (complexCircleToCircleOne w))))ᴴ +
      (1 - R x) = (w : ℂ) • R x + (1 - R x)
  rw [positiveBottTensorLowerIso_hom, positiveBottTensorUpperIso_hom,
    tensorMatrix_conjTranspose, tensorMatrix_mul,
    P.conjTranspose_eq x, P.mul_self x]
  change tensorMatrix (P x)
      (positiveBottLowerAnchorIso.hom
        (circleToLower (complexCircleToCircleOne w)) *
      (positiveBottUpperAnchorIso.hom
        (circleToUpper (complexCircleToCircleOne w)))ᴴ) +
      (1 - R x) = (w : ℂ) • R x + (1 - R x)
  rw [positiveBottAnchorIso_transition w, tensorMatrix_smul_right,
    tensorMatrix_eq_kron]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
