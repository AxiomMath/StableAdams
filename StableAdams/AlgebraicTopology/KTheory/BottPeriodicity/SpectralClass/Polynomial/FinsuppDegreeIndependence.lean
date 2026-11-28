module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Finsupp
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.PadShift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grade independence of a Finsupp polynomial spectral class

When the advertised polynomial grade rises past the support, the new
coefficient is literally zero. The graded block-pencil padding theorem then
shows that its genuine spectral K₀ class is independent of every advertised
grade at or above the support-derived bound.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A graded circle-invertible polynomial has a genuine spectral K₀ class. -/
def gradedMatrixBlockPencilSpectralKZero
    {d : ℕ} (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    KZeroSpace X :=
  parametricPencilSpectralKZero X
    (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
    (gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha)

/-- The graded spectral class depends only on its coefficient array. -/
theorem gradedMatrixBlockPencilSpectralKZero_congr
    {d : ℕ} (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (hab : a = b)
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ))) :
    gradedMatrixBlockPencilSpectralKZero X a ha =
      gradedMatrixBlockPencilSpectralKZero X b hb := by
  subst b
  rfl

/-- The Finsupp polynomial represented at any bounding advertised grade. -/
def matrixPolynomialGradedSpectralKZero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d)
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    KZeroSpace X :=
  gradedMatrixBlockPencilSpectralKZero X
    (matrixPolynomialGradedCoefficients X b d)
    (matrixPolynomialGradedCoefficients_unit X b d hd hb)

/-- Above the support, increasing the advertised grade appends exactly one
zero continuous matrix coefficient. -/
theorem matrixPolynomialGradedCoefficients_succ_eq_pad
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d) :
    matrixPolynomialGradedCoefficients X b (d + 1) =
      gradedMatrixPolynomialPad X (matrixPolynomialGradedCoefficients X b d) := by
  have hnot : d + 1 ∉ b.support := by
    intro hmem
    have hle : d + 1 ≤ matrixPolynomialDegreeBound X b := by
      change d + 1 ≤ b.support.sup (fun k : ℕ => k)
      exact Finset.le_sup (f := fun k : ℕ => k) hmem
    omega
  have hzero : b (d + 1) = 0 := Finsupp.notMem_support_iff.mp hnot
  funext j
  refine Fin.lastCases ?_ ?_ j
  · dsimp only [matrixPolynomialGradedCoefficients]
    unfold gradedMatrixPolynomialPad
    have hs := Fin.snoc_last
      (α := fun _ : Fin (d + 2) => C(X, Matrix ι ι ℂ))
      (p := matrixPolynomialGradedCoefficients X b d)
      (x := (0 : C(X, Matrix ι ι ℂ)))
    exact hzero.trans hs.symm
  · intro j
    dsimp only [matrixPolynomialGradedCoefficients]
    unfold gradedMatrixPolynomialPad
    have hs := Fin.snoc_castSucc
      (α := fun _ : Fin (d + 2) => C(X, Matrix ι ι ℂ))
      (p := matrixPolynomialGradedCoefficients X b d)
      (x := (0 : C(X, Matrix ι ι ℂ))) (i := j)
    exact hs.symm


/-- One literal zero-coefficient grade increase leaves the actual spectral
K₀ class of a Finsupp polynomial unchanged. -/
theorem matrixPolynomialGradedSpectralKZero_succ [CompactSpace X]
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d)
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    matrixPolynomialGradedSpectralKZero X b (d + 1)
      (le_trans hd (Nat.le_succ d)) hb =
    matrixPolynomialGradedSpectralKZero X b d hd hb := by
  let a := matrixPolynomialGradedCoefficients X b d
  let ha := matrixPolynomialGradedCoefficients_unit X b d hd hb
  have heq : matrixPolynomialGradedCoefficients X b (d + 1) =
      gradedMatrixPolynomialPad X a :=
    matrixPolynomialGradedCoefficients_succ_eq_pad X b d hd
  calc
    matrixPolynomialGradedSpectralKZero X b (d + 1)
        (le_trans hd (Nat.le_succ d)) hb =
      gradedMatrixBlockPencilSpectralKZero X
        (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha) := by
          apply gradedMatrixBlockPencilSpectralKZero_congr X
          exact heq
    _ = gradedMatrixBlockPencilSpectralKZero X a ha :=
      gradedMatrixBlockPencil_pad_spectralKZero X a ha
    _ = matrixPolynomialGradedSpectralKZero X b d hd hb := rfl

/-- At its native support-derived grade the Finsupp spectral class is the
existing block-pencil spectral class. -/
theorem matrixPolynomialGradedSpectralKZero_native
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    matrixPolynomialGradedSpectralKZero X b (matrixPolynomialDegreeBound X b)
      le_rfl (matrixPolynomialCircleEval_unit_of_block X b hb) =
    matrixPolynomialBlockPencilSpectralKZero X b hb :=
  (matrixPolynomialBlockPencilSpectralKZero_eq_graded X b hb).symm

/-- Every advertised grade above the Finsupp support bound gives the same
spectral class as the support-derived grade. -/
theorem matrixPolynomialGradedSpectralKZero_eq_support [CompactSpace X]
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (d : ℕ)
    (hd : matrixPolynomialDegreeBound X b ≤ d)
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    matrixPolynomialGradedSpectralKZero X b d hd hb =
      matrixPolynomialGradedSpectralKZero X b
        (matrixPolynomialDegreeBound X b) le_rfl hb := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
      exact (matrixPolynomialGradedSpectralKZero_succ X b d hd hb).trans ih

/-- Every bounding advertised grade has the existing Finsupp block-pencil
spectral class. -/
theorem matrixPolynomialGradedSpectralKZero_eq_native [CompactSpace X]
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle,
      IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (d : ℕ) (hd : matrixPolynomialDegreeBound X b ≤ d) :
    matrixPolynomialGradedSpectralKZero X b d hd
      (matrixPolynomialCircleEval_unit_of_block X b hb) =
    matrixPolynomialBlockPencilSpectralKZero X b hb :=
  (matrixPolynomialGradedSpectralKZero_eq_support X b d hd
    (matrixPolynomialCircleEval_unit_of_block X b hb)).trans
      (matrixPolynomialGradedSpectralKZero_native X b hb)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
