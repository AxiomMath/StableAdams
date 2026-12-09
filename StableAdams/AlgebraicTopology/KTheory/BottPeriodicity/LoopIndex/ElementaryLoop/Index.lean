module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.Laurent
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.SpectralClass
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentRepresentative
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyTrivial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Corrected spectral index of an elementary projection loop

The exact Laurent loop `z⁻¹P + (1-P)` clears at shift one to the polynomial
`P + z(1-P)`. The correction subtracts its spectral class `[1-P]` from
one full finite trivial class, giving precisely `[P]` in genuine K₀.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {n : ℕ}

/-- The cleared elementary Laurent polynomial has degree at most one. -/
theorem elementaryProjectionLaurentCoefficients_degree_le_one
    (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialDegreeBound X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (elementaryProjectionLaurentCoefficients X P) 1) ≤ 1 := by
  rw [elementaryProjectionLaurentCoefficients_cleared]
  unfold matrixPolynomialDegreeBound
  apply Finset.sup_le
  intro k hk
  have hk' := Finsupp.support_add hk
  rcases Finset.mem_union.mp hk' with hzero | hone
  · have h := Finsupp.support_single_subset hzero
    have heq : k = 0 := Finset.mem_singleton.mp h
    omega
  · have h := Finsupp.support_single_subset hone
    have heq : k = 1 := Finset.mem_singleton.mp h
    omega

/-- At advertised grade one, the cleared Finsupp coefficients coincide
with the continuous coefficients of the literal degree-one block pencil. -/
theorem elementaryProjectionLaurentCoefficients_graded
    (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialGradedCoefficients X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (elementaryProjectionLaurentCoefficients X P) 1) 1 =
      elementaryProjectionPolynomialFamily X P := by
  rw [elementaryProjectionLaurentCoefficients_cleared]
  funext j
  fin_cases j
  · have h : ((Finsupp.single (0 : ℕ) (projectionFamilyCoefficient X P) +
        Finsupp.single 1 (projectionFamilyCoefficient X P.complement) :
        ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) 0) =
        projectionFamilyCoefficient X P := by simp
    exact h
  · have h : ((Finsupp.single (0 : ℕ) (projectionFamilyCoefficient X P) +
        Finsupp.single 1 (projectionFamilyCoefficient X P.complement) :
        ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) 1) =
        projectionFamilyCoefficient X P.complement := by simp
    exact h

/-- The finite spectral class of the cleared ordinary polynomial is the
K₀ class of the complementary projection family. -/
theorem elementaryProjectionLaurentCoefficients_cleared_spectralKZero
    [CompactSpace X] (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (elementaryProjectionLaurentCoefficients X P) 1)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X
        (elementaryProjectionLaurentCoefficients X P) 1
        (elementaryProjectionLaurentCoefficients_shift_le_one X P)
        (elementaryProjectionLaurentCoefficients_unit X P)) =
      P.complement.toKZero := by
  let a := elementaryProjectionLaurentCoefficients X P
  let b := matrixLaurentPolynomialCoefficientsAtShift X a 1
  let ha := elementaryProjectionLaurentCoefficients_unit X P
  let hr := elementaryProjectionLaurentCoefficients_shift_le_one X P
  let hb := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a 1 hr ha
  let hc := matrixPolynomialCircleEval_unit_of_block X b hb
  let hd := elementaryProjectionLaurentCoefficients_degree_le_one X P
  have heq : matrixPolynomialGradedCoefficients X b 1 =
      elementaryProjectionPolynomialFamily X P :=
    elementaryProjectionLaurentCoefficients_graded X P
  change matrixPolynomialBlockPencilSpectralKZero X b hb = P.complement.toKZero
  calc
    matrixPolynomialBlockPencilSpectralKZero X b hb =
        matrixPolynomialGradedSpectralKZero X b 1 hd hc :=
      (matrixPolynomialGradedSpectralKZero_eq_native X b hb 1 hd).symm
    _ = gradedMatrixBlockPencilSpectralKZero X
          (elementaryProjectionPolynomialFamily X P)
          (elementaryProjectionPolynomialFamily_blockUnit X P) := by
      exact gradedMatrixBlockPencilSpectralKZero_congr X
        (matrixPolynomialGradedCoefficients X b 1)
        (elementaryProjectionPolynomialFamily X P) heq
        (matrixPolynomialGradedCoefficients_unit X b 1 hd hc)
        (elementaryProjectionPolynomialFamily_blockUnit X P)
    _ = P.complement.toKZero :=
      elementaryProjectionPolynomialFamily_spectralKZero X P

/-- The corrected finite Laurent spectral class of `z⁻¹P + (1-P)` is
exactly the genuine projection-cycle K₀ class `[P]`. -/
theorem elementaryProjectionLaurentCoefficients_spectralIndex
    [CompactSpace X] (P : ProjectionFamily X (Fin n)) :
    matrixLaurentSpectralIndex X
      (elementaryProjectionLaurentCoefficients X P)
      (elementaryProjectionLaurentCoefficients_unit X P) = P.toKZero := by
  let a := elementaryProjectionLaurentCoefficients X P
  let ha := elementaryProjectionLaurentCoefficients_unit X P
  let hr := elementaryProjectionLaurentCoefficients_shift_le_one X P
  let b := matrixLaurentPolynomialCoefficientsAtShift X a 1
  let hb := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a 1 hr ha
  have hspec : matrixPolynomialBlockPencilSpectralKZero X b hb =
      P.complement.toKZero :=
    elementaryProjectionLaurentCoefficients_cleared_spectralKZero X P
  have hfull : P.toKZero + P.complement.toKZero =
      (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero := by
    rw [Fintype.card_fin]
    simpa only [Cofiber.fullFamily_eq_trivial] using
      (Cofiber.ProjectionFamily.toKZero_add_complement_eq_full P)
  calc
    matrixLaurentSpectralIndex X a ha =
        matrixLaurentCorrectedSpectralKZero X a 1 hr ha :=
      (matrixLaurentCorrectedSpectralKZero_eq_native X a 1 hr ha).symm
    _ = (ProjectionFamily.trivial X
          (Fin (Fintype.card (Fin n)))).toKZero -
          matrixPolynomialBlockPencilSpectralKZero X b hb := by
      simp only [matrixLaurentCorrectedSpectralKZero, one_smul]
      rfl
    _ = (ProjectionFamily.trivial X
          (Fin (Fintype.card (Fin n)))).toKZero -
          P.complement.toKZero := by rw [hspec]
    _ = P.toKZero := by
      rw [← hfull]
      abel

/-- The representative-independent index of the exact elementary loop
`z⁻¹P + (1-P)` returns `[P]`. -/
theorem elementaryProjectionLoop_spectralIndex
    [T35Space X] [CompactSpace X]
    (P : ProjectionFamily X (Fin n)) :
    matrixLoopSpectralIndex X
      (matrixLaurentEval X (elementaryProjectionLaurentCoefficients X P))
      (elementaryProjectionLaurentCoefficients_unit X P) = P.toKZero := by
  rw [matrixLoopSpectralIndex_laurentEval]
  exact elementaryProjectionLaurentCoefficients_spectralIndex X P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
