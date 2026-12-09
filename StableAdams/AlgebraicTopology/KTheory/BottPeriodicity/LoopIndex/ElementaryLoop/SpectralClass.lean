module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppDegreeIndependence
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.OfProjectionFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LowerTriangular
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.ZeroAndTrivialFamily
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Triangular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectral class of the elementary projection loop

For a continuous Hermitian projection family `P`, the polynomial
`P + z(1-P)` has an invertible circle boundary. Its literal degree-one block
pencil has genuine spectral K₀ class equal to the class of `P.complement`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {n : ℕ}

/-- The continuous coefficients of the degree-one polynomial `P + z(1-P)`. -/
def elementaryProjectionPolynomialFamily
    (P : ProjectionFamily X (Fin n)) :
    Fin 2 → C(X, Matrix (Fin n) (Fin n) ℂ) :=
  fun j => if j = 0 then projectionFamilyCoefficient X P
    else projectionFamilyCoefficient X P.complement

/-- At every parameter, these are the literal coefficients used in the
finite block-pencil calculation. -/
theorem elementaryProjectionPolynomialFamily_apply
    (P : ProjectionFamily X (Fin n)) (x : X) :
    (fun j => elementaryProjectionPolynomialFamily X P j x) =
      elementaryProjectionPolynomial (P x) := by
  funext j
  fin_cases j <;>
    rfl

/-- The finite polynomial evaluates to the usual projection loop. -/
theorem elementaryProjectionPolynomialFamily_eval
    (P : ProjectionFamily X (Fin n)) (x : X) (z : ℂ) :
    finiteMatrixPolynomialEval
      (fun j => elementaryProjectionPolynomialFamily X P j x) z =
      P x + z • (1 - P x) := by
  rw [elementaryProjectionPolynomialFamily_apply]
  simp [finiteMatrixPolynomialEval, elementaryProjectionPolynomial,
    Fin.sum_univ_two]

/-- The literal degree-one block pencil is invertible on the unit circle. -/
theorem elementaryProjectionPolynomialFamily_blockUnit
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => elementaryProjectionPolynomialFamily X P j p.1) (p.2 : ℂ)) := by
  apply (finiteMatrixBlockPencil_isUnit_iff
    (fun j => elementaryProjectionPolynomialFamily X P j p.1) (p.2 : ℂ)).2
  rw [elementaryProjectionPolynomialFamily_eval]
  have heq : P p.1 + (p.2 : ℂ) • (1 - P p.1) =
      1 + ((p.2 : ℂ) - 1) • P.complement p.1 := by
    change P p.1 + (p.2 : ℂ) • (1 - P p.1) =
      1 + ((p.2 : ℂ) - 1) • (1 - P p.1)
    module
  rw [heq]
  exact projectionFamilyPencilUnit X P.complement p

/-- The normalized coefficient of the actual continuous degree-one block
pencil is a reindexed lower triangular family, with complementary projection
and zero on its diagonal. -/
theorem elementaryProjectionPolynomialFamily_normalized_reindex
    (P : ProjectionFamily X (Fin n)) :
    reindexedCoefficientFamily X (elementaryTwoBlockEquiv (ι := Fin n)).symm
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (elementaryProjectionPolynomialFamily X P)
        (elementaryProjectionPolynomialFamily_blockUnit X P)) =
    lowerTriangularCoefficientFamily X
      (projectionFamilyCoefficient X P.complement)
      (-projectionFamilyCoefficient X P)
      (projectionFamilyCoefficient X (ProjectionFamily.zero X (Fin n))) := by
  apply ContinuousMap.ext
  intro x
  change Matrix.reindex (elementaryTwoBlockEquiv (ι := Fin n)).symm
      (elementaryTwoBlockEquiv (ι := Fin n)).symm
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (elementaryProjectionPolynomialFamily X P)
        (elementaryProjectionPolynomialFamily_blockUnit X P) x) =
    Matrix.fromBlocks (P.complement x) 0 (-P x)
      ((ProjectionFamily.zero X (Fin n)) x)
  rw [gradedMatrixBlockPencilNormalizedCoefficient_apply,
    elementaryProjectionPolynomialFamily_apply]
  rw [elementaryProjectionBlockNormalized_reindex (P x) (P.mul_self x)]
  rfl

/-- The genuine finite nonnormal contour class of the literal degree-one
block pencil of `P + z(1-P)` is the K₀ class of `P.complement`. -/
theorem elementaryProjectionPolynomialFamily_spectralKZero
    [CompactSpace X] (P : ProjectionFamily X (Fin n)) :
    gradedMatrixBlockPencilSpectralKZero X
      (elementaryProjectionPolynomialFamily X P)
      (elementaryProjectionPolynomialFamily_blockUnit X P) =
      P.complement.toKZero := by
  let E := gradedMatrixBlockPencilNormalizedCoefficient X
    (elementaryProjectionPolynomialFamily X P)
    (elementaryProjectionPolynomialFamily_blockUnit X P)
  let hE := gradedMatrixBlockPencilNormalizedCoefficient_unit X
    (elementaryProjectionPolynomialFamily X P)
    (elementaryProjectionPolynomialFamily_blockUnit X P)
  let Q := projectionFamilyCoefficient X P.complement
  let B := -projectionFamilyCoefficient X P
  let Z := projectionFamilyCoefficient X (ProjectionFamily.zero X (Fin n))
  let hQ := projectionFamilyPencilUnit X P.complement
  let hZ := projectionFamilyPencilUnit X (ProjectionFamily.zero X (Fin n))
  have heq : reindexedCoefficientFamily X
      (elementaryTwoBlockEquiv (ι := Fin n)).symm E =
      lowerTriangularCoefficientFamily X Q B Z :=
    elementaryProjectionPolynomialFamily_normalized_reindex X P
  change parametricPencilSpectralKZero X E hE = P.complement.toKZero
  calc
    parametricPencilSpectralKZero X E hE =
        parametricPencilSpectralKZero X
          (reindexedCoefficientFamily X
            (elementaryTwoBlockEquiv (ι := Fin n)).symm E)
          (reindexedCoefficientFamily_unit X
            (elementaryTwoBlockEquiv (ι := Fin n)).symm E hE) :=
      (parametricPencilSpectralKZero_reindexed X
        (elementaryTwoBlockEquiv (ι := Fin n)).symm E hE).symm
    _ = parametricPencilSpectralKZero X
          (lowerTriangularCoefficientFamily X Q B Z)
          (lowerTriangularCoefficientFamily_unit X Q B Z hQ hZ) := by
      congr 1
    _ = parametricPencilSpectralKZero X Q hQ +
          parametricPencilSpectralKZero X Z hZ :=
      parametricPencilSpectralKZero_lowerTriangular X Q B Z hQ hZ
    _ = P.complement.toKZero := by
      rw [parametricPencilSpectralKZero_projection,
        parametricPencilSpectralKZero_projection,
        zeroProjectionFamily_toKZero, add_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
