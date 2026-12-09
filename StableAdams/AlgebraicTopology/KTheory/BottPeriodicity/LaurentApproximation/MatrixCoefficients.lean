module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.Matrix
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite matrix Laurent coefficients

The entrywise finite Laurent approximation is regrouped into one continuous
matrix coefficient at each of finitely many integer exponents. The resulting
finite Laurent polynomial has the same norm and invertible-interpolation
properties. This presentation is the input to finite block-pencil
linearization in the Bott index argument.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
variable (X : Type*) [TopologicalSpace X]

def scalarLaurentCoefficients
    (c : (C(X, ℂ) × ℤ) →₀ ℂ) : ℤ →₀ C(X, ℂ) :=
  c.sum fun q a => Finsupp.single q.2 (a • q.1)

theorem finiteLaurentSum_eq_scalarLaurentCoefficients_sum
    (c : (C(X, ℂ) × ℤ) →₀ ℂ) (p : X × Circle) :
    finiteLaurentSum X c p =
      (scalarLaurentCoefficients X c).sum
        (fun n a => a p.1 * (p.2 : ℂ) ^ n) := by
  rw [finiteLaurentSum_apply]
  unfold scalarLaurentCoefficients
  rw [Finsupp.sum_sum_index]
  · simp [smul_eq_mul, mul_assoc]
  · intro n
    simp
  · intro n a b
    simp [add_mul]


open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentCoefficientMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- The Laurent coefficient at one integer exponent. -/
def matrixLaurentCoefficient
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) (n : ℤ) : C(X, Matrix ι ι ℂ) :=
  ⟨fun x i j => scalarLaurentCoefficients X (c i j) n x,
    continuous_matrix fun i j => (scalarLaurentCoefficients X (c i j) n).continuous⟩

/-- A finite set containing every exponent of every matrix entry. -/
def matrixLaurentExponents
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) : Finset ℤ :=
  Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun j => (scalarLaurentCoefficients X (c i j)).support

omit [DecidableEq ι] in
private theorem scalar_support_subset_matrix_exponents
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) (i j : ι) :
    (scalarLaurentCoefficients X (c i j)).support ⊆ matrixLaurentExponents X c := by
  intro n hn
  simp only [matrixLaurentExponents, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i, j, hn⟩

private theorem matrixLaurentCoefficient_eq_zero_of_not_mem
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) (n : ℤ)
    (hn : n ∉ matrixLaurentExponents X c) :
    matrixLaurentCoefficient X c n = 0 := by
  ext x i j
  have hnij : n ∉ (scalarLaurentCoefficients X (c i j)).support := by
    intro h
    exact hn (scalar_support_subset_matrix_exponents X c i j h)
  have hzero := Finsupp.notMem_support_iff.mp hnij
  change scalarLaurentCoefficients X (c i j) n x = 0
  simp [hzero]

/-- Collect all matrix entries by their integer Laurent exponent. -/
def matrixLaurentCoefficients
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) : ℤ →₀ C(X, Matrix ι ι ℂ) :=
  Finsupp.onFinset (matrixLaurentExponents X c)
    (matrixLaurentCoefficient X c)
    (by
      intro n hn
      by_contra hnot
      exact hn (matrixLaurentCoefficient_eq_zero_of_not_mem X c n hnot))

@[simp] theorem matrixLaurentCoefficients_apply
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) (n : ℤ) :
    matrixLaurentCoefficients X c n = matrixLaurentCoefficient X c n :=
  Finsupp.onFinset_apply

/-- A matrix of finite Laurent sums is a single finite sum of matrix
coefficients indexed by integer exponents. -/
theorem finiteLaurentMatrix_eq_matrixLaurentCoefficients_sum
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) (p : X × Circle) :
    finiteLaurentMatrix X c p =
      (matrixLaurentCoefficients X c).sum
        (fun n A => (p.2 : ℂ) ^ n • A p.1) := by
  ext i j
  change finiteLaurentSum X (c i j) p =
    ((matrixLaurentCoefficients X c).sum
      (fun n A => (p.2 : ℂ) ^ n • A p.1)) i j
  rw [finiteLaurentSum_eq_scalarLaurentCoefficients_sum X (c i j) p]
  let E := matrixLaurentExponents X c
  rw [Finsupp.sum_of_support_subset
    (scalarLaurentCoefficients X (c i j))
    (scalar_support_subset_matrix_exponents X c i j)]
  · rw [Finsupp.sum_of_support_subset
      (matrixLaurentCoefficients X c)
      (show (matrixLaurentCoefficients X c).support ⊆ E by
        exact Finsupp.support_onFinset_subset)]
    · simp only [Matrix.sum_apply, Matrix.smul_apply,
        matrixLaurentCoefficients_apply]
      change (∑ n ∈ E, (scalarLaurentCoefficients X (c i j) n) p.1 *
          (p.2 : ℂ) ^ n) =
        (∑ n ∈ E, (p.2 : ℂ) ^ n * (scalarLaurentCoefficients X (c i j) n) p.1)
      exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    · intro n hn
      simp
  · intro n hn
    simp


/-- One matrix Laurent monomial with an entire matrix coefficient family. -/
def matrixLaurentMonomial (n : ℤ) (A : C(X, Matrix ι ι ℂ)) :
    C(X × Circle, Matrix ι ι ℂ) :=
  ⟨fun p => circlePower X n p • A p.1,
    (circlePower X n).continuous.smul (A.continuous.comp continuous_fst)⟩

/-- A finite Laurent matrix polynomial with continuous matrix coefficients. -/
def matrixLaurentEval (a : ℤ →₀ C(X, Matrix ι ι ℂ)) :
    C(X × Circle, Matrix ι ι ℂ) :=
  a.sum fun n A => matrixLaurentMonomial X n A

@[simp] theorem matrixLaurentEval_apply
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixLaurentEval X a p =
      a.sum (fun n A => (p.2 : ℂ) ^ n • A p.1) := by
  simp [matrixLaurentEval, matrixLaurentMonomial, Finsupp.sum,
    circlePower, Circle.coe_zpow]

/-- The entrywise approximation is an actual finite Laurent matrix polynomial. -/
theorem finiteLaurentMatrix_eq_matrixLaurentEval
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) :
    finiteLaurentMatrix X c = matrixLaurentEval X (matrixLaurentCoefficients X c) := by
  apply ContinuousMap.ext
  intro p
  rw [matrixLaurentEval_apply]
  exact finiteLaurentMatrix_eq_matrixLaurentCoefficients_sum X c p


/-- Every compact-parameter matrix family has an arbitrarily close finite
Laurent polynomial with one continuous matrix coefficient per exponent. -/
theorem exists_matrix_laurent_polynomial_approximation
    [T35Space X] [CompactSpace X]
    (F : C(X × Circle, Matrix ι ι ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℤ →₀ C(X, Matrix ι ι ℂ), ‖matrixLaurentEval X a - F‖ < ε := by
  obtain ⟨c, hc⟩ := exists_finite_laurent_matrix_approximation X F ε hε
  exact ⟨matrixLaurentCoefficients X c, by
    rwa [finiteLaurentMatrix_eq_matrixLaurentEval X c] at hc⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
