module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.ZeroAndTrivialFamily
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zero and identity endpoints for arbitrary finite spectral indices

The genuine spectral K₀ construction uses a canonical finite relabelling.
These endpoint calculations identify its zero and identity coefficients on
any finite matrix index, including the added block of a graded pencil.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The constant zero coefficient family on an arbitrary finite index. -/
def constantZeroCoefficient : C(X, Matrix ι ι ℂ) :=
  ⟨fun _ => 0, continuous_const⟩

/-- The constant identity coefficient family on an arbitrary finite index. -/
def constantOneCoefficient : C(X, Matrix ι ι ℂ) :=
  ⟨fun _ => 1, continuous_const⟩

/-- The normalized boundary of the zero coefficient is invertible. -/
theorem constantZeroCoefficient_unit (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) • constantZeroCoefficient X ι p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) • (0 : Matrix ι ι ℂ))
  simp

/-- The normalized boundary of the identity coefficient is invertible. -/
theorem constantOneCoefficient_unit (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) • constantOneCoefficient X ι p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) • (1 : Matrix ι ι ℂ))
  exact idempotentPencil_isUnit (1 : Matrix ι ι ℂ)
    (by simp) (p.2 : ℂ) (Circle.coe_ne_zero p.2)

/-- A constant zero coefficient has zero genuine spectral K₀ class on
any finite matrix index. -/
theorem parametricPencilSpectralKZero_constantZero :
    parametricPencilSpectralKZero X
      (constantZeroCoefficient X ι) (constantZeroCoefficient_unit X ι) = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have heq : reindexedCoefficientFamily X e (constantZeroCoefficient X ι) =
      projectionFamilyCoefficient X
        (ProjectionFamily.zero X (Fin (Fintype.card ι))) := by
    apply ContinuousMap.ext
    intro x
    ext i j
    rfl
  calc
    parametricPencilSpectralKZero X
        (constantZeroCoefficient X ι) (constantZeroCoefficient_unit X ι) =
      parametricPencilSpectralKZero X
        (reindexedCoefficientFamily X e (constantZeroCoefficient X ι))
        (reindexedCoefficientFamily_unit X e
          (constantZeroCoefficient X ι) (constantZeroCoefficient_unit X ι)) :=
        (parametricPencilSpectralKZero_reindexed X e _ _).symm
    _ = parametricPencilSpectralKZero X
          (projectionFamilyCoefficient X
            (ProjectionFamily.zero X (Fin (Fintype.card ι))))
          (projectionFamilyPencilUnit X
            (ProjectionFamily.zero X (Fin (Fintype.card ι)))) := by
        congr 1
    _ = 0 := parametricPencilSpectralKZero_zero X (Fintype.card ι)

/-- A constant identity coefficient has the genuine spectral K₀ class of
the full finite trivial family of the same cardinality. -/
theorem parametricPencilSpectralKZero_constantOne :
    parametricPencilSpectralKZero X
      (constantOneCoefficient X ι) (constantOneCoefficient_unit X ι) =
    (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have heq : reindexedCoefficientFamily X e (constantOneCoefficient X ι) =
      projectionFamilyCoefficient X
        (ProjectionFamily.trivial X (Fin (Fintype.card ι))) := by
    apply ContinuousMap.ext
    intro x
    ext i j
    change Matrix.reindex e e (1 : Matrix ι ι ℂ) i j =
      (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  calc
    parametricPencilSpectralKZero X
        (constantOneCoefficient X ι) (constantOneCoefficient_unit X ι) =
      parametricPencilSpectralKZero X
        (reindexedCoefficientFamily X e (constantOneCoefficient X ι))
        (reindexedCoefficientFamily_unit X e
          (constantOneCoefficient X ι) (constantOneCoefficient_unit X ι)) :=
        (parametricPencilSpectralKZero_reindexed X e _ _).symm
    _ = parametricPencilSpectralKZero X
          (projectionFamilyCoefficient X
            (ProjectionFamily.trivial X (Fin (Fintype.card ι))))
          (projectionFamilyPencilUnit X
            (ProjectionFamily.trivial X (Fin (Fintype.card ι)))) := by
        congr 1
    _ = _ := parametricPencilSpectralKZero_one X (Fintype.card ι)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
