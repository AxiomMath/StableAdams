module

public import StableAdams.Analysis.Matrix.Projection.Orthogonalization
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous orthogonalization of a parametric finite idempotent

The positive definite denominator is invertible for every finite complex
matrix. Its explicit inverse turns a continuous family of algebraic
idempotents into a continuous family of Hermitian projections.
-/

open scoped Matrix
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Conjugate transpose is continuous in the finite matrix entries. -/
theorem continuous_conjTranspose_matrix :
    Continuous (fun Q : Matrix κ κ ℂ => Qᴴ) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun Q : Matrix κ κ ℂ => star (Q j i))
  exact (continuous_apply_apply j i).star

/-- The orthogonalization formula varies continuously for all finite
complex matrices, independently of idempotence. -/
theorem continuous_orthogonalizedIdempotent :
    Continuous (fun Q : Matrix κ κ ℂ => orthogonalizedIdempotent Q) := by
  have hcstar : Continuous (fun Q : Matrix κ κ ℂ => Qᴴ) :=
    continuous_conjTranspose_matrix
  have hcsub : Continuous (fun Q : Matrix κ κ ℂ => Q - Qᴴ) :=
    continuous_id.sub hcstar
  have hcD : Continuous (fun Q : Matrix κ κ ℂ =>
      idempotentOrthogonalDenominator Q) := by
    change Continuous (fun Q : Matrix κ κ ℂ => 1 + (Q - Qᴴ) * (Q - Qᴴ)ᴴ)
    exact continuous_const.add (hcsub.mul (hcstar.comp hcsub))
  have hcG : Continuous (fun Q : Matrix κ κ ℂ => Q * Qᴴ) :=
    continuous_id.mul hcstar
  have hcInv : Continuous (fun Q : Matrix κ κ ℂ =>
      (idempotentOrthogonalDenominator Q)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro Q
    have hdet : (idempotentOrthogonalDenominator Q).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (idempotentOrthogonalDenominator_isUnit Q)).ne_zero
    have hci : ContinuousAt Ring.inverse
        (idempotentOrthogonalDenominator Q).det := by
      simpa only [Ring.inverse_eq_inv'] using
        (NormedField.continuousAt_inv.mpr hdet)
    exact (continuousAt_matrix_inv _ hci).comp hcD.continuousAt
  exact hcInv.mul hcG

variable (X : Type*) [TopologicalSpace X]

/-- A continuous family of algebraic idempotents becomes a genuine
continuous family of orthogonal projections on the same trivial bundle. -/
def orthogonalizedProjectionFamily
    (A : C(X, Matrix κ κ ℂ)) (hA : ∀ x, A x * A x = A x) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily X κ where
  toFun x := orthogonalizedIdempotent (A x)
  continuous_toFun := continuous_orthogonalizedIdempotent.comp A.continuous
  isProjection x := orthogonalizedIdempotent_isStarProjection (A x) (hA x)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
