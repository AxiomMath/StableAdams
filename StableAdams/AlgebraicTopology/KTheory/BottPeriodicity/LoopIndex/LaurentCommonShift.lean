module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppLinearHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Clearing two Laurent matrix polynomials by a common monomial

A single exponent shift above both Laurent supports clears all negative
powers. Their shifted ordinary polynomial evaluations are the same circle
monomial times the original Laurent evaluations. Consequently an invertible
straight line of Laurent evaluations remains an invertible straight line of
the ordinary polynomial evaluations at this common shift.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- Shift every supported Laurent exponent by a chosen nonnegative bound. -/
def matrixLaurentPolynomialCoefficientsAtShift
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ) :
    ℕ →₀ C(X, Matrix ι ι ℂ) :=
  a.sum fun n A => Finsupp.single (n + (r : ℤ)).toNat A

private theorem exponent_add_common_shift_nonneg
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    {n : ℤ} (hn : n ∈ a.support) :
    0 ≤ n + (r : ℤ) := by
  have habs : n.natAbs ≤ matrixLaurentShift X a := Finset.le_sup hn
  have hcast : (n.natAbs : ℤ) ≤ (r : ℤ) := by exact_mod_cast (le_trans habs hr)
  have hneg : -(n.natAbs : ℤ) ≤ n := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le n
  linarith

/-- At a bound above the Laurent support, the shifted ordinary polynomial
evaluates to the original Laurent polynomial times one circle monomial. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_eval
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r) (p : X × Circle) :
    matrixPolynomialCircleEval X (matrixLaurentPolynomialCoefficientsAtShift X a r) p =
      (p.2 : ℂ) ^ r • matrixLaurentEval X a p := by
  rw [matrixPolynomialCircleEval_apply]
  unfold matrixLaurentPolynomialCoefficientsAtShift
  rw [Finsupp.sum_sum_index]
  · simp only [matrixLaurentEval_apply, Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro n hn
    have hnonneg := exponent_add_common_shift_nonneg X a r hr hn
    have hpow : (p.2 : ℂ) ^ (n + (r : ℤ)).toNat =
        (p.2 : ℂ) ^ r * (p.2 : ℂ) ^ n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
      rw [zpow_add₀ (Circle.coe_ne_zero p.2), mul_comm, zpow_natCast]
    rw [Finsupp.sum_single_index (by simp)]
    rw [hpow, smul_smul]
  · intro k
    simp
  · intro k A B
    simp [smul_add]

/-- The real straight-line interpolation between two commonly shifted
polynomials is the same invertible circle monomial times the original
Laurent straight-line interpolation. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_linearEval
    (a b : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (ha : matrixLaurentShift X a ≤ r)
    (hb : matrixLaurentShift X b ≤ r)
    (p : (X × Set.Icc (0 : ℝ) 1) × Circle) :
    matrixPolynomialCircleEval X (matrixLaurentPolynomialCoefficientsAtShift X a r)
        (p.1.1, p.2) +
      (p.1.2 : ℝ) •
        (matrixPolynomialCircleEval X (matrixLaurentPolynomialCoefficientsAtShift X b r)
            (p.1.1, p.2) -
          matrixPolynomialCircleEval X (matrixLaurentPolynomialCoefficientsAtShift X a r)
            (p.1.1, p.2)) =
    (p.2 : ℂ) ^ r •
      (matrixLaurentEval X a (p.1.1, p.2) +
        (p.1.2 : ℝ) •
          (matrixLaurentEval X b (p.1.1, p.2) -
            matrixLaurentEval X a (p.1.1, p.2))) := by
  rw [matrixLaurentPolynomialCoefficientsAtShift_eval X a r ha,
    matrixLaurentPolynomialCoefficientsAtShift_eval X b r hb]
  rw [← smul_sub, smul_comm (p.1.2 : ℝ) ((p.2 : ℂ) ^ r), ← smul_add]

private theorem isUnit_complex_smul_matrix
    (z : ℂ) (M : Matrix ι ι ℂ) (hz : z ≠ 0) (hM : IsUnit M) :
    IsUnit (z • M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)).mul
    ((Matrix.isUnit_iff_isUnit_det M).mp hM)

/-- An invertible Laurent straight line remains invertible after clearing
both negative supports by the same monomial. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_linearUnit
    (a b : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (ha : matrixLaurentShift X a ≤ r)
    (hb : matrixLaurentShift X b ≤ r)
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (matrixLaurentEval X a (p.1.1, p.2) +
        (p.1.2 : ℝ) •
          (matrixLaurentEval X b (p.1.1, p.2) -
            matrixLaurentEval X a (p.1.1, p.2))))
    (p : (X × Set.Icc (0 : ℝ) 1) × Circle) :
    IsUnit (matrixPolynomialCircleEval X
        (matrixLaurentPolynomialCoefficientsAtShift X a r) (p.1.1, p.2) +
      (p.1.2 : ℝ) •
        (matrixPolynomialCircleEval X
            (matrixLaurentPolynomialCoefficientsAtShift X b r) (p.1.1, p.2) -
          matrixPolynomialCircleEval X
            (matrixLaurentPolynomialCoefficientsAtShift X a r) (p.1.1, p.2))) := by
  rw [matrixLaurentPolynomialCoefficientsAtShift_linearEval X a b r ha hb p]
  exact isUnit_complex_smul_matrix ((p.2 : ℂ) ^ r) _
    (pow_ne_zero _ (Circle.coe_ne_zero p.2)) (h p)


/-- Clearing a Laurent polynomial by any sufficiently large common monomial
produces an ordinary polynomial with an invertible genuine block-pencil
circle boundary. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_blockUnit
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (p : X × Circle) :
    IsUnit (matrixPolynomialBlockPencilCircle X
      (matrixLaurentPolynomialCoefficientsAtShift X a r) p) := by
  apply (matrixPolynomialBlockPencilCircle_isUnit_iff X
    (matrixLaurentPolynomialCoefficientsAtShift X a r) p).2
  rw [matrixLaurentPolynomialCoefficientsAtShift_eval X a r hr]
  exact isUnit_complex_smul_matrix ((p.2 : ℂ) ^ r) _
    (pow_ne_zero _ (Circle.coe_ne_zero p.2)) (ha p)

/-- Two circle-invertible Laurent matrix polynomials whose straight-line
circle interpolation remains invertible have equal genuine finite spectral
K₀ classes after clearing both with the same monomial. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_spectralKZero_eq
    [CompactSpace X]
    (a b : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (ha : matrixLaurentShift X a ≤ r)
    (hb : matrixLaurentShift X b ≤ r)
    (hua : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hub : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (matrixLaurentEval X a (p.1.1, p.2) +
        (p.1.2 : ℝ) •
          (matrixLaurentEval X b (p.1.1, p.2) -
            matrixLaurentEval X a (p.1.1, p.2)))) :
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X a r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r ha hua) =
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X b r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X b r hb hub) := by
  let pa := matrixLaurentPolynomialCoefficientsAtShift X a r
  let pb := matrixLaurentPolynomialCoefficientsAtShift X b r
  let d := max (matrixPolynomialDegreeBound X pa) (matrixPolynomialDegreeBound X pb)
  have hda : matrixPolynomialDegreeBound X pa ≤ d := le_max_left _ _
  have hdb : matrixPolynomialDegreeBound X pb ≤ d := le_max_right _ _
  exact matrixPolynomialBlockPencilSpectralKZero_linearHomotopy_of_circleEval
    X pa pb
    (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r ha hua)
    (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X b r hb hub)
    d hda hdb
    (matrixLaurentPolynomialCoefficientsAtShift_linearUnit X a b r ha hb h)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
