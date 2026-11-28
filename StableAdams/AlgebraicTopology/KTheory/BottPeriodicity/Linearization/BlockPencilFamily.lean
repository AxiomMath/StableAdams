module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.PolynomialShift
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Continuous families of finite matrix block pencils

A compact family of invertible matrix loops is approximated by a polynomial
family with an invertible circle boundary. The general finite block pencil
converts that polynomial into an affine matrix family of larger rank and
preserves boundary invertibility for every parameter.
-/

open scoped Matrix.Norms.Operator
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- A finite upper bound for all nonzero polynomial coefficients. -/
def matrixPolynomialDegreeBound
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) : ℕ := b.support.sup (fun k : ℕ => k)

private theorem matrixPolynomial_support_subset_range
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    b.support ⊆ Finset.range (matrixPolynomialDegreeBound X b + 1) := by
  intro k hk
  have hle : k ≤ matrixPolynomialDegreeBound X b := by
    change k ≤ b.support.sup (fun k : ℕ => k)
    exact Finset.le_sup (f := fun k : ℕ => k) hk
  simp only [Finset.mem_range]
  omega

private theorem finiteMatrixPolynomialEval_eq_finsupp
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (z : ℂ) :
    b.sum (fun k B => z ^ k • B x) =
      finiteMatrixPolynomialEval
        (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val x) z := by
  unfold finiteMatrixPolynomialEval
  calc
    b.sum (fun k B => z ^ k • B x) =
        ∑ k ∈ Finset.range (matrixPolynomialDegreeBound X b + 1),
          z ^ k • (b k) x := by
            rw [Finsupp.sum_of_support_subset b
              (matrixPolynomial_support_subset_range X b)]
            intro k hk
            simp
    _ = ∑ j : Fin (matrixPolynomialDegreeBound X b + 1),
          z ^ j.val • (b j.val) x := by
            exact (Fin.sum_univ_eq_sum_range
              (fun k : ℕ => z ^ k • (b k) x)
              (matrixPolynomialDegreeBound X b + 1)).symm

private theorem matrixPolynomialCircleEval_eq_finite
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixPolynomialCircleEval X b p =
      finiteMatrixPolynomialEval
        (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1)
        (p.2 : ℂ) := by
  rw [matrixPolynomialCircleEval_apply]
  exact finiteMatrixPolynomialEval_eq_finsupp X b p.1 (p.2 : ℂ)

/-- Evaluate the same finite polynomial at arbitrary complex points. -/
def matrixPolynomialComplexMonomial
    (k : ℕ) (B : C(X, Matrix ι ι ℂ)) :
    C(X × ℂ, Matrix ι ι ℂ) :=
  ⟨fun p => p.2 ^ k • B p.1,
    (continuous_snd.pow k).smul (B.continuous.comp continuous_fst)⟩

/-- The complex-domain polynomial family used in the block pencil. -/
def matrixPolynomialComplexEval
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) : C(X × ℂ, Matrix ι ι ℂ) :=
  b.sum fun k B => matrixPolynomialComplexMonomial X k B

@[simp] theorem matrixPolynomialComplexEval_apply
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × ℂ) :
    matrixPolynomialComplexEval X b p =
      b.sum (fun k B => p.2 ^ k • B p.1) := by
  simp [matrixPolynomialComplexEval, matrixPolynomialComplexMonomial, Finsupp.sum]

theorem matrixPolynomialComplexEval_eq_finite
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × ℂ) :
    matrixPolynomialComplexEval X b p =
      finiteMatrixPolynomialEval
        (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1)
        p.2 := by
  rw [matrixPolynomialComplexEval_apply]
  exact finiteMatrixPolynomialEval_eq_finsupp X b p.1 p.2

theorem matrixPolynomialCircleEval_eq_complexEval
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixPolynomialCircleEval X b p =
      matrixPolynomialComplexEval X b (p.1, (p.2 : ℂ)) := by
  rw [matrixPolynomialCircleEval_apply, matrixPolynomialComplexEval_apply]


local instance blockMatrixTopology (d : ℕ) : TopologicalSpace
    (Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ)).toUniformSpace.toTopologicalSpace

/-- The polynomial block pencil varies continuously with the parameter and
with the complex variable. -/
def matrixPolynomialBlockPencilComplex
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X × ℂ, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ⟨fun p => finiteMatrixBlockPencil
      (fun j => b j.val p.1) p.2,
    continuous_matrix fun r c => by
      unfold finiteMatrixBlockPencil
      split_ifs <;> fun_prop⟩

/-- Restrict the continuous polynomial pencil to the unit circle. -/
def matrixPolynomialBlockPencilCircle
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X × Circle, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ⟨fun p => matrixPolynomialBlockPencilComplex X b (p.1, (p.2 : ℂ)),
    by fun_prop⟩

/-- A point on the circle is invertible for the finite block pencil precisely
when it is invertible for the original matrix polynomial. -/
theorem matrixPolynomialBlockPencilCircle_isUnit_iff
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    IsUnit (matrixPolynomialBlockPencilCircle X b p) ↔
      IsUnit (matrixPolynomialCircleEval X b p) := by
  change IsUnit (finiteMatrixBlockPencil
      (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1)
      (p.2 : ℂ)) ↔ IsUnit (matrixPolynomialCircleEval X b p)
  rw [finiteMatrixBlockPencil_isUnit_iff]
  exact (matrixPolynomialCircleEval_eq_finite X b p).symm ▸ Iff.rfl

/-- The constant leading matrix in the parametrized block pencil. -/
def matrixPolynomialBlockPencilLeading
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ContinuousMap.const X
    (finiteMatrixBlockPencilLeading (matrixPolynomialDegreeBound X b) ι)

/-- The parameter-dependent constant coefficient of the block pencil. -/
def matrixPolynomialBlockPencilConstant
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ⟨fun x => finiteMatrixBlockPencilConstant (fun j => b j.val x),
    continuous_matrix fun r c => by
      unfold finiteMatrixBlockPencilConstant
      split_ifs <;> fun_prop⟩

/-- The family really is an affine matrix pencil in the complex variable. -/
theorem matrixPolynomialBlockPencilComplex_affine
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × ℂ) :
    matrixPolynomialBlockPencilComplex X b p =
      p.2 • matrixPolynomialBlockPencilLeading X b p.1 +
        matrixPolynomialBlockPencilConstant X b p.1 := by
  exact finiteMatrixBlockPencil_affine
    (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1) p.2

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
