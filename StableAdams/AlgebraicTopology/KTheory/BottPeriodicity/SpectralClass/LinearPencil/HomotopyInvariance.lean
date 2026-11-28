module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.SpectralProjection
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Reindex
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of finite nonnormal spectral classes

An invertible homotopy of normalized matrix pencils has a continuous
spectral projection family over the whole product with the time interval.
The existing finite projection-cycle time-slice theorem therefore identifies
the two endpoint K₀ classes over a compact spatial base.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The finite spectral projection family, indexed by a canonical `Fin` type
so that it defines a projection cycle. -/
def parametricPencilSpectralFinFamily
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    ProjectionFamily X (Fin (Fintype.card κ)) :=
  StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex
    (parametricPencilOrthogonalizedProjectionFamily X A h)
    (Fintype.equivFin κ).symm

/-- The actual finite projection-cycle K₀ class of a continuous normalized
pencil with invertible unit-circle boundary. -/
def parametricPencilSpectralKZero
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    KZeroSpace X :=
  (parametricPencilSpectralFinFamily X A h).toKZero

variable {X}

/-- The continuous coefficient family at a fixed homotopy time. -/
def pencilCoefficientTimeSlice
    (A : C(X × Set.Icc (0 : ℝ) 1, Matrix κ κ ℂ))
    (t : Set.Icc (0 : ℝ) 1) : C(X, Matrix κ κ ℂ) :=
  ⟨fun x => A (x, t),
    A.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The unit-circle boundary stays invertible on every time slice. -/
theorem pencilCoefficientTimeSlice_unit
    (A : C(X × Set.Icc (0 : ℝ) 1, Matrix κ κ ℂ))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (t : Set.Icc (0 : ℝ) 1) (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) • pencilCoefficientTimeSlice A t p.1) :=
  h ((p.1, t), p.2)

/-- A time slice of the spectral family is exactly the spectral family of
the coefficient's time slice, including the canonical finite reindexing. -/
theorem parametricPencilSpectralFinFamily_timeSlice
    (A : C(X × Set.Icc (0 : ℝ) 1, Matrix κ κ ℂ))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (t : Set.Icc (0 : ℝ) 1) :
    (parametricPencilSpectralFinFamily (X × Set.Icc (0 : ℝ) 1) A h).timeSlice t =
      parametricPencilSpectralFinFamily X (pencilCoefficientTimeSlice A t)
        (pencilCoefficientTimeSlice_unit A h t) := by
  apply ProjectionFamily.ext
  intro x
  change
    (orthogonalizedIdempotent
      (parametricPencilSpectralProjection (X × Set.Icc (0 : ℝ) 1) A h (x, t))).submatrix
        (Fintype.equivFin κ).symm (Fintype.equivFin κ).symm =
    (orthogonalizedIdempotent
      (parametricPencilSpectralProjection X (pencilCoefficientTimeSlice A t)
        (pencilCoefficientTimeSlice_unit A h t) x)).submatrix
        (Fintype.equivFin κ).symm (Fintype.equivFin κ).symm
  rw [parametricPencilSpectralProjection_apply,
    parametricPencilSpectralProjection_apply]
  rfl

/-- Homotopic normalized coefficients with invertible unit-circle pencils
have the same actual finite projection-cycle K₀ class. -/
theorem parametricPencilSpectralKZero_homotopy [CompactSpace X]
    (A : C(X × Set.Icc (0 : ℝ) 1, Matrix κ κ ℂ))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilSpectralKZero X
        (pencilCoefficientTimeSlice A (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (pencilCoefficientTimeSlice_unit A h (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      parametricPencilSpectralKZero X
        (pencilCoefficientTimeSlice A (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (pencilCoefficientTimeSlice_unit A h (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
  let P := parametricPencilSpectralFinFamily (X × Set.Icc (0 : ℝ) 1) A h
  change
    (parametricPencilSpectralFinFamily X
      (pencilCoefficientTimeSlice A (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (pencilCoefficientTimeSlice_unit A h (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))).toKZero =
    (parametricPencilSpectralFinFamily X
      (pencilCoefficientTimeSlice A (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (pencilCoefficientTimeSlice_unit A h (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))).toKZero
  rw [← parametricPencilSpectralFinFamily_timeSlice A h
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1),
    ← parametricPencilSpectralFinFamily_timeSlice A h
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)]
  exact P.toKZero_timeSlice_zero_eq_one

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
