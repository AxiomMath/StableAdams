module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.OfProjectionFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The elementary projection loop as an exact Laurent polynomial

The loop `z⁻¹ P + (1-P)` is represented by two Laurent coefficients. At
clearing shift one, its ordinary polynomial is the degree-one polynomial
`P + z(1-P)` whose actual finite spectral class was calculated separately.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {n : ℕ}

local instance elementaryLoopMatrixTopology :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The two Laurent coefficients of `z⁻¹ P + (1-P)`. -/
def elementaryProjectionLaurentCoefficients
    (P : ProjectionFamily X (Fin n)) :
    ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ) :=
  Finsupp.single (-1) (projectionFamilyCoefficient X P) +
    Finsupp.single 0 (projectionFamilyCoefficient X P.complement)

/-- This finite Laurent expression evaluates to the elementary loop. -/
theorem elementaryProjectionLaurentCoefficients_eval
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    matrixLaurentEval X (elementaryProjectionLaurentCoefficients X P) p =
      (p.2 : ℂ)⁻¹ • P p.1 + (1 - P p.1) := by
  rw [matrixLaurentEval_apply]
  change ((Finsupp.single (-1) (projectionFamilyCoefficient X P) +
    Finsupp.single 0 (projectionFamilyCoefficient X P.complement)).sum
      (fun k A => (p.2 : ℂ) ^ k • A p.1)) = _
  rw [Finsupp.sum_single_add_single (-1 : ℤ) 0
    (projectionFamilyCoefficient X P)
    (projectionFamilyCoefficient X P.complement)
    (fun k A => (p.2 : ℂ) ^ k • A p.1)
    (by norm_num) (by intro k; simp)]
  simp [projectionFamilyCoefficient]

/-- The exact Laurent loop has an invertible boundary at every parameter. -/
theorem elementaryProjectionLaurentCoefficients_unit
    (P : ProjectionFamily X (Fin n)) (p : X × Circle) :
    IsUnit (matrixLaurentEval X (elementaryProjectionLaurentCoefficients X P) p) := by
  rw [elementaryProjectionLaurentCoefficients_eval]
  have heq : (p.2 : ℂ)⁻¹ • P p.1 + (1 - P p.1) =
      1 + ((p.2 : ℂ)⁻¹ - 1) • P p.1 := by module
  rw [heq]
  exact idempotentPencil_isUnit (P p.1) (P.mul_self p.1)
    ((p.2 : ℂ)⁻¹) (inv_ne_zero (Circle.coe_ne_zero p.2))

/-- One Laurent clearing shift bounds both supported exponents. -/
theorem elementaryProjectionLaurentCoefficients_shift_le_one
    (P : ProjectionFamily X (Fin n)) :
    matrixLaurentShift X (elementaryProjectionLaurentCoefficients X P) ≤ 1 := by
  unfold matrixLaurentShift
  apply Finset.sup_le
  intro k hk
  have hk' := Finsupp.support_add hk
  rcases Finset.mem_union.mp hk' with hneg | hzero
  · have h := Finsupp.support_single_subset hneg
    have heq : k = (-1 : ℤ) := Finset.mem_singleton.mp h
    subst k
    norm_num
  · have h := Finsupp.support_single_subset hzero
    have heq : k = (0 : ℤ) := Finset.mem_singleton.mp h
    subst k
    norm_num

/-- Clearing at shift one yields exactly the two polynomial coefficients
`P` and `P.complement` at ordinary powers zero and one. -/
theorem elementaryProjectionLaurentCoefficients_cleared
    (P : ProjectionFamily X (Fin n)) :
    matrixLaurentPolynomialCoefficientsAtShift X
      (elementaryProjectionLaurentCoefficients X P) 1 =
    Finsupp.single 0 (projectionFamilyCoefficient X P) +
      Finsupp.single 1 (projectionFamilyCoefficient X P.complement) := by
  change ((Finsupp.single (-1) (projectionFamilyCoefficient X P) +
    Finsupp.single 0 (projectionFamilyCoefficient X P.complement)).sum
      (fun k A => Finsupp.single (k + (1 : ℤ)).toNat A)) = _
  rw [Finsupp.sum_single_add_single (-1 : ℤ) 0
    (projectionFamilyCoefficient X P)
    (projectionFamilyCoefficient X P.complement)
    (fun k A => Finsupp.single (k + (1 : ℤ)).toNat A)
    (by norm_num) (by intro k; simp)]
  norm_num
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
