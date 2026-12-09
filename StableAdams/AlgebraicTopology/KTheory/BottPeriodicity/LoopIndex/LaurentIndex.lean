module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentShiftSpectralClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clearing-shift independence and Laurent spectral class comparison

For a circle-invertible Laurent matrix polynomial, the expression
`r • [full] - [spectral class of z^r a]` does not depend on any clearing
shift above its support. Two Laurent representatives connected by an
invertible straight line have the same corrected class. This remains a
statement about finite Laurent representatives; constructing an index of
arbitrary invertible loops requires a uniform comparison of approximants.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentIndexMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- The corrected genuine spectral K₀ class of a Laurent polynomial at one
clearing shift. The sign follows the `z⁻¹` Bott clutching convention. -/
def matrixLaurentCorrectedSpectralKZero
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    KZeroSpace X :=
  r • (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero -
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X a r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha)

/-- Use the native support-derived shift to name the corrected finite
Laurent spectral class. -/
def matrixLaurentSpectralIndex
    (a : ℤ →₀ C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    KZeroSpace X :=
  matrixLaurentCorrectedSpectralKZero X a (matrixLaurentShift X a) le_rfl ha

variable [CompactSpace X]

/-- Raising the Laurent clearing shift by one leaves its corrected class
unchanged. -/
theorem matrixLaurentCorrectedSpectralKZero_succ
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    matrixLaurentCorrectedSpectralKZero X a (r + 1)
      (le_trans hr (Nat.le_succ r)) ha =
    matrixLaurentCorrectedSpectralKZero X a r hr ha := by
  unfold matrixLaurentCorrectedSpectralKZero
  rw [matrixLaurentPolynomialCoefficientsAtShift_succ_spectralKZero X a r hr ha]
  rw [add_smul, one_smul]
  abel

/-- Every clearing exponent above support computes the same corrected
spectral class as the native support-derived exponent. -/
theorem matrixLaurentCorrectedSpectralKZero_eq_native
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    matrixLaurentCorrectedSpectralKZero X a r hr ha =
      matrixLaurentSpectralIndex X a ha := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
      exact (matrixLaurentCorrectedSpectralKZero_succ X a r hr ha).trans ih

/-- An invertible straight line between two finite Laurent matrix loops
identifies their corrected genuine spectral K₀ classes. -/
theorem matrixLaurentSpectralIndex_linearHomotopy
    (a b : ℤ →₀ C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hb : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (matrixLaurentEval X a (p.1.1, p.2) +
        (p.1.2 : ℝ) •
          (matrixLaurentEval X b (p.1.1, p.2) -
            matrixLaurentEval X a (p.1.1, p.2)))) :
    matrixLaurentSpectralIndex X a ha =
      matrixLaurentSpectralIndex X b hb := by
  let r := max (matrixLaurentShift X a) (matrixLaurentShift X b)
  have hra : matrixLaurentShift X a ≤ r := le_max_left _ _
  have hrb : matrixLaurentShift X b ≤ r := le_max_right _ _
  have hclass := matrixLaurentPolynomialCoefficientsAtShift_spectralKZero_eq
    X a b r hra hrb ha hb h
  have hcorr : matrixLaurentCorrectedSpectralKZero X a r hra ha =
      matrixLaurentCorrectedSpectralKZero X b r hrb hb := by
    unfold matrixLaurentCorrectedSpectralKZero
    rw [hclass]
  calc
    matrixLaurentSpectralIndex X a ha =
      matrixLaurentCorrectedSpectralKZero X a r hra ha :=
        (matrixLaurentCorrectedSpectralKZero_eq_native X a r hra ha).symm
    _ = matrixLaurentCorrectedSpectralKZero X b r hrb hb := hcorr
    _ = matrixLaurentSpectralIndex X b hb :=
      matrixLaurentCorrectedSpectralKZero_eq_native X b r hrb hb

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
