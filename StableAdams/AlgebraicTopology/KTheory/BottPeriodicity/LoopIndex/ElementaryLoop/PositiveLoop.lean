module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.SpectralClass
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.PadShift
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentRepresentative
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The corrected index of a positive elementary projection loop

The explicit Bott north/south sections have positive equator coordinate.
For a finite projection `P`, the positive loop `zP + (1-P)` has corrected
spectral index `-[P]`. This fixes the sign needed in the external Bott
projection/clutching comparison.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {n : ℕ}

private theorem projection_complement_complement
    (P : ProjectionFamily X (Fin n)) : P.complement.complement = P := by
  apply ProjectionFamily.ext
  intro x
  change 1 - (1 - P x) = P x
  abel

section PositiveLoopCoefficients

local instance positiveLoopMatrixTopology :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The exact two-coefficient Laurent presentation of `zP + (1-P)`. -/
def positiveProjectionLaurentCoefficients
    (P : ProjectionFamily X (Fin n)) :
    ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ) :=
  Finsupp.single 0 (projectionFamilyCoefficient X P.complement) +
    Finsupp.single 1 (projectionFamilyCoefficient X P)

/-- The Laurent presentation evaluates to the positive elementary loop. -/
theorem positiveProjectionLaurentCoefficients_eval
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    matrixLaurentEval X (positiveProjectionLaurentCoefficients X P) p =
      (p.2 : ℂ) • P p.1 + (1 - P p.1) := by
  rw [matrixLaurentEval_apply]
  change ((Finsupp.single (0 : ℤ) (projectionFamilyCoefficient X P.complement) +
    Finsupp.single 1 (projectionFamilyCoefficient X P)).sum
      (fun k A => (p.2 : ℂ) ^ k • A p.1)) = _
  rw [Finsupp.sum_single_add_single (0 : ℤ) 1
    (projectionFamilyCoefficient X P.complement)
    (projectionFamilyCoefficient X P)
    (fun k A => (p.2 : ℂ) ^ k • A p.1)
    (by norm_num) (by intro k; simp)]
  simp only [zpow_zero, one_smul, zpow_one, projectionFamilyCoefficient,
    ContinuousMap.coe_mk, ProjectionFamily.complement_apply]
  abel

/-- Every value of the positive elementary loop is invertible. -/
theorem positiveProjectionLaurentCoefficients_unit
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    IsUnit (matrixLaurentEval X (positiveProjectionLaurentCoefficients X P) p) := by
  rw [positiveProjectionLaurentCoefficients_eval]
  have heq : (p.2 : ℂ) • P p.1 + (1 - P p.1) =
      1 + ((p.2 : ℂ) - 1) • P p.1 := by module
  rw [heq]
  exact idempotentPencil_isUnit (P p.1) (P.mul_self p.1)
    (p.2 : ℂ) (Circle.coe_ne_zero p.2)

/-- The support-derived Laurent clearing shift is at most one. -/
theorem positiveProjectionLaurentCoefficients_shift_le_one
    (P : ProjectionFamily X (Fin n)) :
    matrixLaurentShift X (positiveProjectionLaurentCoefficients X P) ≤ 1 := by
  unfold matrixLaurentShift
  apply Finset.sup_le
  intro k hk
  have hk' := Finsupp.support_add hk
  rcases Finset.mem_union.mp hk' with hzero | hone
  · have h := Finsupp.support_single_subset hzero
    have heq : k = 0 := Finset.mem_singleton.mp h
    subst k
    norm_num
  · have h := Finsupp.support_single_subset hone
    have heq : k = 1 := Finset.mem_singleton.mp h
    subst k
    norm_num

/-- Clearing at shift one prepends zero to the two ordinary coefficients. -/
theorem positiveProjectionLaurentCoefficients_cleared
    (P : ProjectionFamily X (Fin n)) :
    matrixLaurentPolynomialCoefficientsAtShift X
      (positiveProjectionLaurentCoefficients X P) 1 =
      Finsupp.single 1 (projectionFamilyCoefficient X P.complement) +
        Finsupp.single 2 (projectionFamilyCoefficient X P) := by
  change ((Finsupp.single (0 : ℤ) (projectionFamilyCoefficient X P.complement) +
    Finsupp.single 1 (projectionFamilyCoefficient X P)).sum
      (fun k A => Finsupp.single (k + (1 : ℤ)).toNat A)) = _
  rw [Finsupp.sum_single_add_single (0 : ℤ) 1
    (projectionFamilyCoefficient X P.complement)
    (projectionFamilyCoefficient X P)
    (fun k A => Finsupp.single (k + (1 : ℤ)).toNat A)
    (by norm_num) (by intro k; simp)]
  norm_num
  rfl

end PositiveLoopCoefficients

/-- The cleared polynomial has degree at most two. -/
theorem positiveProjectionLaurentCoefficients_degree_le_two
    (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialDegreeBound X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (positiveProjectionLaurentCoefficients X P) 1) ≤ 2 := by
  rw [positiveProjectionLaurentCoefficients_cleared]
  unfold matrixPolynomialDegreeBound
  apply Finset.sup_le
  intro k hk
  have hk' := Finsupp.support_add hk
  rcases Finset.mem_union.mp hk' with hone | htwo
  · have h := Finsupp.support_single_subset hone
    have heq : k = 1 := Finset.mem_singleton.mp h
    omega
  · have h := Finsupp.support_single_subset htwo
    have heq : k = 2 := Finset.mem_singleton.mp h
    omega

/-- Its grade-two coefficients are a literal `z` shift of the elementary
polynomial `P.complement + zP`. -/
theorem positiveProjectionLaurentCoefficients_graded
    (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialGradedCoefficients X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (positiveProjectionLaurentCoefficients X P) 1) 2 =
      gradedMatrixPolynomialShift X
        (elementaryProjectionPolynomialFamily X P.complement) := by
  rw [positiveProjectionLaurentCoefficients_cleared]
  funext j
  refine Fin.cases ?_ ?_ j
  · change (Finsupp.single 1 (projectionFamilyCoefficient X P.complement) +
        Finsupp.single 2 (projectionFamilyCoefficient X P) :
        ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) 0 = 0
    simp
  · intro j
    fin_cases j
    · change (Finsupp.single 1 (projectionFamilyCoefficient X P.complement) +
          Finsupp.single 2 (projectionFamilyCoefficient X P) :
          ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) 1 =
          projectionFamilyCoefficient X P.complement
      simp
    · change (Finsupp.single 1 (projectionFamilyCoefficient X P.complement) +
          Finsupp.single 2 (projectionFamilyCoefficient X P) :
          ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) 2 =
          projectionFamilyCoefficient X P.complement.complement
      rw [projection_complement_complement]
      simp

/-- The genuine finite spectral class of the cleared positive loop is one
full coefficient space plus `[P]`. -/
theorem positiveProjectionLaurentCoefficients_cleared_spectralKZero
    [CompactSpace X] (P : ProjectionFamily X (Fin n)) :
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (positiveProjectionLaurentCoefficients X P) 1)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X
        (positiveProjectionLaurentCoefficients X P) 1
        (positiveProjectionLaurentCoefficients_shift_le_one X P)
        (positiveProjectionLaurentCoefficients_unit X P)) =
      (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero +
        P.toKZero := by
  let a := positiveProjectionLaurentCoefficients X P
  let b := matrixLaurentPolynomialCoefficientsAtShift X a 1
  let ha := positiveProjectionLaurentCoefficients_unit X P
  let hr := positiveProjectionLaurentCoefficients_shift_le_one X P
  let hb := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a 1 hr ha
  let hc := matrixPolynomialCircleEval_unit_of_block X b hb
  let hd := positiveProjectionLaurentCoefficients_degree_le_two X P
  have heq : matrixPolynomialGradedCoefficients X b 2 =
      gradedMatrixPolynomialShift X
        (elementaryProjectionPolynomialFamily X P.complement) :=
    positiveProjectionLaurentCoefficients_graded X P
  change matrixPolynomialBlockPencilSpectralKZero X b hb =
    (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero + P.toKZero
  calc
    matrixPolynomialBlockPencilSpectralKZero X b hb =
        matrixPolynomialGradedSpectralKZero X b 2 hd hc :=
      (matrixPolynomialGradedSpectralKZero_eq_native X b hb 2 hd).symm
    _ = gradedMatrixBlockPencilSpectralKZero X
          (gradedMatrixPolynomialShift X
            (elementaryProjectionPolynomialFamily X P.complement))
          (gradedMatrixPolynomialShift_unit X
            (elementaryProjectionPolynomialFamily X P.complement)
            (elementaryProjectionPolynomialFamily_blockUnit X P.complement)) := by
      exact gradedMatrixBlockPencilSpectralKZero_congr X
        (matrixPolynomialGradedCoefficients X b 2)
        (gradedMatrixPolynomialShift X
          (elementaryProjectionPolynomialFamily X P.complement)) heq
        (matrixPolynomialGradedCoefficients_unit X b 2 hd hc)
        (gradedMatrixPolynomialShift_unit X
          (elementaryProjectionPolynomialFamily X P.complement)
          (elementaryProjectionPolynomialFamily_blockUnit X P.complement))
    _ = (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero +
          gradedMatrixBlockPencilSpectralKZero X
            (elementaryProjectionPolynomialFamily X P.complement)
            (elementaryProjectionPolynomialFamily_blockUnit X P.complement) :=
      gradedMatrixBlockPencil_shift_spectralKZero X
        (elementaryProjectionPolynomialFamily X P.complement)
        (elementaryProjectionPolynomialFamily_blockUnit X P.complement)
    _ = (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero +
          P.toKZero := by
      rw [elementaryProjectionPolynomialFamily_spectralKZero,
        projection_complement_complement]

/-- The corrected spectral index of `zP+(1-P)` is `-[P]`. -/
theorem positiveProjectionLaurentCoefficients_spectralIndex
    [CompactSpace X] (P : ProjectionFamily X (Fin n)) :
    matrixLaurentSpectralIndex X
      (positiveProjectionLaurentCoefficients X P)
      (positiveProjectionLaurentCoefficients_unit X P) = -P.toKZero := by
  let a := positiveProjectionLaurentCoefficients X P
  let ha := positiveProjectionLaurentCoefficients_unit X P
  let hr := positiveProjectionLaurentCoefficients_shift_le_one X P
  let b := matrixLaurentPolynomialCoefficientsAtShift X a 1
  let hb := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a 1 hr ha
  have hspec : matrixPolynomialBlockPencilSpectralKZero X b hb =
      (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero + P.toKZero :=
    positiveProjectionLaurentCoefficients_cleared_spectralKZero X P
  calc
    matrixLaurentSpectralIndex X a ha =
        matrixLaurentCorrectedSpectralKZero X a 1 hr ha :=
      (matrixLaurentCorrectedSpectralKZero_eq_native X a 1 hr ha).symm
    _ = (ProjectionFamily.trivial X
          (Fin (Fintype.card (Fin n)))).toKZero -
          matrixPolynomialBlockPencilSpectralKZero X b hb := by
      simp only [matrixLaurentCorrectedSpectralKZero, one_smul]
      rfl
    _ = -P.toKZero := by rw [hspec]; abel

/-- The representative-independent finite spectral index of the positive
projection loop returns `-[P]`. -/
theorem positiveProjectionLoop_spectralIndex
    [T35Space X] [CompactSpace X]
    (P : ProjectionFamily X (Fin n)) :
    matrixLoopSpectralIndex X
      (matrixLaurentEval X (positiveProjectionLaurentCoefficients X P))
      (positiveProjectionLaurentCoefficients_unit X P) = -P.toKZero := by
  rw [matrixLoopSpectralIndex_laurentEval]
  exact positiveProjectionLaurentCoefficients_spectralIndex X P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
