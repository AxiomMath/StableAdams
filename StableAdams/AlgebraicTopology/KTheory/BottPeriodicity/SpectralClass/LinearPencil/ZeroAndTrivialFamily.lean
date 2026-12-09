module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.OfProjectionFamily
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zero and identity blocks in the finite spectral K₀ class

The genuine spectral class vanishes on a zero matrix coefficient. An identity
coefficient has the class of the full finite trivial bundle. Combining these
calculations with diagonal additivity gives the endpoint classes needed for
grade padding and multiplication by the circle coordinate. The block-pencil
identifications and their triangular homotopies are separate obligations.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]

/-- A zero projection family of any finite size represents zero in the actual
projection-cycle Grothendieck group. -/
theorem zeroProjectionFamily_toKZero (n : ℕ) :
    (ProjectionFamily.zero X (Fin n)).toKZero = 0 := by
  have hcycle : (ProjectionFamily.zero X (Fin n)).toCycle =
      (⟨n, 0, IsStarProjection.zero _⟩ : KTheory.Cycle C(X, ℂ)) := by
    apply KTheory.Cycle.eq_of_proj_eq
    ext i j x
    rfl
  change KZero.mk (ProjectionFamily.zero X (Fin n)).toCycle = 0
  rw [hcycle]
  exact KZero.mk_zero_proj n

/-- The genuine contour construction of the zero normalized coefficient
has zero finite spectral class. -/
theorem parametricPencilSpectralKZero_zero (n : ℕ) :
    parametricPencilSpectralKZero X
      (projectionFamilyCoefficient X (ProjectionFamily.zero X (Fin n)))
      (projectionFamilyPencilUnit X (ProjectionFamily.zero X (Fin n))) = 0 := by
  rw [parametricPencilSpectralKZero_projection]
  exact zeroProjectionFamily_toKZero X n

/-- The genuine contour construction of the identity normalized coefficient
returns the full finite trivial-bundle class. -/
theorem parametricPencilSpectralKZero_one (n : ℕ) :
    parametricPencilSpectralKZero X
      (projectionFamilyCoefficient X (ProjectionFamily.trivial X (Fin n)))
      (projectionFamilyPencilUnit X (ProjectionFamily.trivial X (Fin n))) =
        (ProjectionFamily.trivial X (Fin n)).toKZero :=
  parametricPencilSpectralKZero_projection X _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
