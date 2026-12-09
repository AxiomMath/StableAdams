module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Finsupp
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.LinearHomotopy
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppDegreeIndependence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Common-grade homotopy of Finsupp polynomial spectral classes

A Finsupp polynomial has the same genuine finite spectral class at every
advertised grade above its support. Therefore a coefficientwise homotopy
between two such polynomials at one common grade identifies their original
Finsupp block-pencil spectral classes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- Two Finsupp polynomial block pencils have equal actual finite spectral
K₀ classes when their coefficientwise straight-line interpolation is circle
invertible at one common advertised grade. -/
theorem matrixPolynomialBlockPencilSpectralKZero_linearHomotopy
    (b c : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (hc : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X c p))
    (d : ℕ)
    (hbd : matrixPolynomialDegreeBound X b ≤ d)
    (hcd : matrixPolynomialDegreeBound X c ≤ d)
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixPolynomialEval
        (fun j => gradedMatrixPolynomialLinearHomotopy X
          (matrixPolynomialGradedCoefficients X b d)
          (matrixPolynomialGradedCoefficients X c d) j p.1) (p.2 : ℂ))) :
    matrixPolynomialBlockPencilSpectralKZero X b hb =
      matrixPolynomialBlockPencilSpectralKZero X c hc := by
  let eb := matrixPolynomialCircleEval_unit_of_block X b hb
  let ec := matrixPolynomialCircleEval_unit_of_block X c hc
  let ab := matrixPolynomialGradedCoefficients X b d
  let ac := matrixPolynomialGradedCoefficients X c d
  let hab := matrixPolynomialGradedCoefficients_unit X b d hbd eb
  let hac := matrixPolynomialGradedCoefficients_unit X c d hcd ec
  have hclass : gradedMatrixBlockPencilSpectralKZero X ab hab =
      gradedMatrixBlockPencilSpectralKZero X ac hac := by
    exact gradedMatrixBlockPencil_spectralKZero_linearHomotopy X ab ac hab hac h
  calc
    matrixPolynomialBlockPencilSpectralKZero X b hb =
      matrixPolynomialGradedSpectralKZero X b d hbd eb :=
        (matrixPolynomialGradedSpectralKZero_eq_native X b hb d hbd).symm
    _ = matrixPolynomialGradedSpectralKZero X c d hcd ec := hclass
    _ = matrixPolynomialBlockPencilSpectralKZero X c hc :=
      matrixPolynomialGradedSpectralKZero_eq_native X c hc d hcd


omit [CompactSpace X] in
/-- Evaluation commutes with real straight-line interpolation of all finite
matrix polynomial coefficients. -/
theorem finiteMatrixPolynomialEval_linearHomotopy
    {d : ℕ} (a c : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (x : X) (t : Set.Icc (0 : ℝ) 1) (z : ℂ) :
    finiteMatrixPolynomialEval
      (fun j => gradedMatrixPolynomialLinearHomotopy X a c j (x, t)) z =
    finiteMatrixPolynomialEval (fun j => a j x) z +
      (t : ℝ) • (finiteMatrixPolynomialEval (fun j => c j x) z -
        finiteMatrixPolynomialEval (fun j => a j x) z) := by
  unfold finiteMatrixPolynomialEval
  change (∑ j : Fin (d + 1), z ^ j.val •
      (a j x + (t : ℝ) • (c j x - a j x))) =
    (∑ j : Fin (d + 1), z ^ j.val • a j x) +
      (t : ℝ) • ((∑ j : Fin (d + 1), z ^ j.val • c j x) -
        (∑ j : Fin (d + 1), z ^ j.val • a j x))
  calc
    (∑ j : Fin (d + 1), z ^ j.val •
      (a j x + (t : ℝ) • (c j x - a j x))) =
      (∑ j : Fin (d + 1),
        ((z ^ j.val • a j x) +
          (t : ℝ) • ((z ^ j.val • c j x) - (z ^ j.val • a j x)))) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [smul_add, smul_comm (z ^ j.val) (t : ℝ), smul_sub]
    _ = (∑ j : Fin (d + 1), z ^ j.val • a j x) +
        (t : ℝ) • ((∑ j : Fin (d + 1), z ^ j.val • c j x) -
          (∑ j : Fin (d + 1), z ^ j.val • a j x)) := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum,
              Finset.sum_sub_distrib]

/-- Invertible interpolation of the two original polynomial circle
boundaries identifies their genuine Finsupp spectral K₀ classes. -/
theorem matrixPolynomialBlockPencilSpectralKZero_linearHomotopy_of_circleEval
    (b c : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (hc : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X c p))
    (d : ℕ)
    (hbd : matrixPolynomialDegreeBound X b ≤ d)
    (hcd : matrixPolynomialDegreeBound X c ≤ d)
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (matrixPolynomialCircleEval X b (p.1.1, p.2) +
        (p.1.2 : ℝ) •
          (matrixPolynomialCircleEval X c (p.1.1, p.2) -
            matrixPolynomialCircleEval X b (p.1.1, p.2)))) :
    matrixPolynomialBlockPencilSpectralKZero X b hb =
      matrixPolynomialBlockPencilSpectralKZero X c hc := by
  apply matrixPolynomialBlockPencilSpectralKZero_linearHomotopy
    X b c hb hc d hbd hcd
  intro p
  rw [finiteMatrixPolynomialEval_linearHomotopy X
    (matrixPolynomialGradedCoefficients X b d)
    (matrixPolynomialGradedCoefficients X c d) p.1.1 p.1.2 (p.2 : ℂ)]
  rw [← matrixPolynomialCircleEval_eq_graded X b d hbd (p.1.1, p.2),
    ← matrixPolynomialCircleEval_eq_graded X c d hcd (p.1.1, p.2)]
  exact h p

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
