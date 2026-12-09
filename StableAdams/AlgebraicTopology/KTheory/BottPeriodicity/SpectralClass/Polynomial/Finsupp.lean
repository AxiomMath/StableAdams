module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite polynomial coefficients at an advertised grade

A finitely supported polynomial can be represented at any advertised grade
above its support. Its finite matrix polynomial evaluation and invertible
circle boundary agree with the original Finsupp presentation. At the
support-derived grade, the graded and original spectral K₀ classes agree.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- The coefficients of a Finsupp matrix polynomial at an advertised grade. -/
def matrixPolynomialGradedCoefficients
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ) :
    Fin (d + 1) → C(X, Matrix ι ι ℂ) :=
  fun j => b j.val

private theorem matrixPolynomial_support_subset_grade
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d) :
    b.support ⊆ Finset.range (d + 1) := by
  intro k hk
  have hle : k ≤ matrixPolynomialDegreeBound X b := by
    change k ≤ b.support.sup (fun k : ℕ => k)
    exact Finset.le_sup (f := fun k : ℕ => k) hk
  simp only [Finset.mem_range]
  omega

/-- Finsupp polynomial evaluation equals evaluation of its advertised-grade
finite coefficient array, provided the grade bounds every supported power. -/
theorem matrixPolynomialCircleEval_eq_graded
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d) (p : X × Circle) :
    matrixPolynomialCircleEval X b p =
      finiteMatrixPolynomialEval (fun j : Fin (d + 1) =>
        matrixPolynomialGradedCoefficients X b d j p.1) (p.2 : ℂ) := by
  rw [matrixPolynomialCircleEval_apply]
  unfold finiteMatrixPolynomialEval
  calc
    b.sum (fun k B => (p.2 : ℂ) ^ k • B p.1) =
        ∑ k ∈ Finset.range (d + 1), (p.2 : ℂ) ^ k • (b k) p.1 := by
          rw [Finsupp.sum_of_support_subset b
            (matrixPolynomial_support_subset_grade X b d hd)]
          intro k hk
          simp
    _ = ∑ j : Fin (d + 1),
          (p.2 : ℂ) ^ j.val • matrixPolynomialGradedCoefficients X b d j p.1 := by
          exact (Fin.sum_univ_eq_sum_range
            (fun k : ℕ => (p.2 : ℂ) ^ k • (b k) p.1) (d + 1)).symm

/-- Invertibility of a Finsupp matrix polynomial on the circle transfers to
its literal advertised-grade block pencil. -/
theorem matrixPolynomialGradedCoefficients_unit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d)
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => matrixPolynomialGradedCoefficients X b d j p.1) (p.2 : ℂ)) := by
  apply (finiteMatrixBlockPencil_isUnit_iff
    (fun j => matrixPolynomialGradedCoefficients X b d j p.1) (p.2 : ℂ)).2
  rw [← matrixPolynomialCircleEval_eq_graded X b d hd]
  exact hb p

/-- The original block-pencil boundary supplies an invertible circle
polynomial boundary. -/
theorem matrixPolynomialCircleEval_unit_of_block
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (p : X × Circle) :
    IsUnit (matrixPolynomialCircleEval X b p) :=
  (matrixPolynomialBlockPencilCircle_isUnit_iff X b p).mp (hb p)

/-- At the Finsupp support-derived grade, its normalized coefficient is the
normalized coefficient of the literal graded block pencil. -/
theorem matrixPolynomialBlockPencilNormalizedCoefficient_eq_graded
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    matrixPolynomialBlockPencilNormalizedCoefficient X b hb =
      gradedMatrixBlockPencilNormalizedCoefficient X
        (matrixPolynomialGradedCoefficients X b (matrixPolynomialDegreeBound X b))
        (matrixPolynomialGradedCoefficients_unit X b
          (matrixPolynomialDegreeBound X b) le_rfl
          (matrixPolynomialCircleEval_unit_of_block X b hb)) := by
  rfl

/-- The original Finsupp block-pencil spectral class is exactly its literal
graded polynomial spectral class at the support-derived grade. -/
theorem matrixPolynomialBlockPencilSpectralKZero_eq_graded
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    matrixPolynomialBlockPencilSpectralKZero X b hb =
      parametricPencilSpectralKZero X
        (gradedMatrixBlockPencilNormalizedCoefficient X
          (matrixPolynomialGradedCoefficients X b (matrixPolynomialDegreeBound X b))
          (matrixPolynomialGradedCoefficients_unit X b
            (matrixPolynomialDegreeBound X b) le_rfl
            (matrixPolynomialCircleEval_unit_of_block X b hb)))
        (gradedMatrixBlockPencilNormalizedCoefficient_unit X
          (matrixPolynomialGradedCoefficients X b (matrixPolynomialDegreeBound X b))
          (matrixPolynomialGradedCoefficients_unit X b
            (matrixPolynomialDegreeBound X b) le_rfl
            (matrixPolynomialCircleEval_unit_of_block X b hb))) := by
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
