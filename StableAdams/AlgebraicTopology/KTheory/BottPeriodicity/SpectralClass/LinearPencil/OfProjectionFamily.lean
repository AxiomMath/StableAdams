module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.OrthogonalizationOfProjection
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.Analysis.Matrix.RieszProjection.OfIdempotent
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectral normalization on finite Hermitian projection families

The normalized pencil of an existing finite projection family has a unit
circle boundary. Its genuine Riesz contour integral and subsequent
orthogonalization return the original family. Consequently its finite
spectral K₀ class is the original projection-cycle class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {n : ℕ}

/-- An existing finite projection family, viewed as a continuous matrix
coefficient for the normalized pencil. -/
def projectionFamilyCoefficient
    (P : ProjectionFamily X (Fin n)) : C(X, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun x => P x, P.continuous⟩

/-- The normalized pencil of an idempotent family is invertible everywhere
on the unit-circle boundary. -/
theorem projectionFamilyPencilUnit
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) • projectionFamilyCoefficient X P p.1) := by
  exact idempotentPencil_isUnit (P p.1) (P.mul_self p.1)
    (p.2 : ℂ) (Circle.coe_ne_zero p.2)

/-- The actual parametric contour integral recovers the input projection
family as a continuous matrix-valued function. -/
theorem parametricPencilSpectralProjection_projection
    (P : ProjectionFamily X (Fin n)) :
    parametricPencilSpectralProjection X
      (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P) =
      projectionFamilyCoefficient X P := by
  apply ContinuousMap.ext
  intro x
  rw [parametricPencilSpectralProjection_apply]
  simpa [normalizedPencilSpectralProjection, projectionFamilyCoefficient] using
    (idempotentPencil_riesz_integral_eq (P x) (P.mul_self x))

/-- Orthogonalization of the contour idempotent fixes the original
Hermitian projection family pointwise. -/
theorem parametricPencilOrthogonalizedProjectionFamily_projection
    (P : ProjectionFamily X (Fin n)) :
    parametricPencilOrthogonalizedProjectionFamily X
      (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P) = P := by
  apply ProjectionFamily.ext
  intro x
  change orthogonalizedIdempotent
      (parametricPencilSpectralProjection X
        (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P) x) = P x
  rw [parametricPencilSpectralProjection_projection]
  exact orthogonalizedIdempotent_eq_of_isStarProjection
    (P x) (P.isStarProjection x)

/-- The canonical finite reindexing of the spectral family is precisely
the finite reindexing of the starting projection family. -/
theorem parametricPencilSpectralFinFamily_projection
    (P : ProjectionFamily X (Fin n)) :
    parametricPencilSpectralFinFamily X
      (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P) =
      Cofiber.ProjectionFamily.reindex P (Fintype.equivFin (Fin n)).symm := by
  change Cofiber.ProjectionFamily.reindex
      (parametricPencilOrthogonalizedProjectionFamily X
        (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P))
      (Fintype.equivFin (Fin n)).symm = _
  rw [parametricPencilOrthogonalizedProjectionFamily_projection]

/-- The genuine finite spectral K₀ class of an existing Hermitian
projection family is its original projection-cycle class. -/
theorem parametricPencilSpectralKZero_projection
    (P : ProjectionFamily X (Fin n)) :
    parametricPencilSpectralKZero X
      (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P) =
      P.toKZero := by
  change (parametricPencilSpectralFinFamily X
      (projectionFamilyCoefficient X P) (projectionFamilyPencilUnit X P)).toKZero =
      P.toKZero
  rw [parametricPencilSpectralFinFamily_projection]
  exact (ProjectionFamily.toKZero_reindex_fin P
    (Fintype.equivFin (Fin n)).symm).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
