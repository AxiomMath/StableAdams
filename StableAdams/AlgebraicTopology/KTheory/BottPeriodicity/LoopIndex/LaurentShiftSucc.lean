module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Finsupp
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Successive Laurent clearing shifts and genuine spectral classes

Increasing a Laurent clearing shift by one prepends a zero polynomial
coefficient. This literal equality lets the checked graded block-pencil
shift law account for the full trivial K₀ class added by a monomial.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentShiftSuccMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

private theorem commonShift_exp_nonneg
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

/-- One higher Laurent clearing shift has zero constant coefficient. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_succ_zero
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r) :
    matrixLaurentPolynomialCoefficientsAtShift X a (r + 1) 0 = 0 := by
  unfold matrixLaurentPolynomialCoefficientsAtShift
  rw [Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro n hn
  have hnonneg := commonShift_exp_nonneg X a r hr hn
  have hpos : 0 < (n + ((r + 1 : ℕ) : ℤ)).toNat := by omega
  dsimp only
  simp only [Finsupp.single_apply]
  split_ifs with h
  · exact False.elim ((ne_of_gt hpos) h)
  · rfl

/-- The next coefficient after a higher Laurent clearing shift is exactly
the previous coefficient at the previous shift. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_succ_apply
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r) (k : ℕ) :
    matrixLaurentPolynomialCoefficientsAtShift X a (r + 1) (k + 1) =
      matrixLaurentPolynomialCoefficientsAtShift X a r k := by
  unfold matrixLaurentPolynomialCoefficientsAtShift
  rw [Finsupp.sum_apply, Finsupp.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hnonneg := commonShift_exp_nonneg X a r hr hn
  have hindex : (n + ((r + 1 : ℕ) : ℤ)).toNat =
      (n + (r : ℤ)).toNat + 1 := by omega
  dsimp only
  simp only [Finsupp.single_apply]
  rw [hindex]
  simp

/-- The actual coefficient arrays at successive clearing shifts differ by
the literal graded polynomial z-shift. -/
theorem matrixLaurentPolynomialGradedCoefficients_succ_eq_shift
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r d : ℕ)
    (hr : matrixLaurentShift X a ≤ r) :
    matrixPolynomialGradedCoefficients X
      (matrixLaurentPolynomialCoefficientsAtShift X a (r + 1)) (d + 1) =
    gradedMatrixPolynomialShift X
      (matrixPolynomialGradedCoefficients X
        (matrixLaurentPolynomialCoefficientsAtShift X a r) d) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · change matrixLaurentPolynomialCoefficientsAtShift X a (r + 1) 0 = 0
    exact matrixLaurentPolynomialCoefficientsAtShift_succ_zero X a r hr
  · intro j
    change matrixLaurentPolynomialCoefficientsAtShift X a (r + 1) (j.val + 1) =
      matrixLaurentPolynomialCoefficientsAtShift X a r j.val
    exact matrixLaurentPolynomialCoefficientsAtShift_succ_apply X a r hr j.val

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
