module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Polar normalization of a finite complex matrix

For an invertible matrix `T`, its positive Gram matrix has an invertible
continuous-functional-calculus square root.  The polar factor is unitary.
When `T` intertwines orthogonal projections, the polar factor does too.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

/-- The unitary polar factor of a finite complex matrix. -/
noncomputable def polarUnitary (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  T * (CFC.sqrt (Tᴴ * T))⁻¹

private theorem gram_posDef (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T.det) : (Tᴴ * T).PosDef := by
  have hunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).2 hT
  exact Matrix.PosDef.conjTranspose_mul_self T
    (Matrix.mulVec_injective_iff_isUnit.2 hunit)

theorem polarSqrt_isUnit (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T.det) : IsUnit (CFC.sqrt (Tᴴ * T)) := by
  have hG := gram_posDef T hT
  exact (CFC.isUnit_sqrt_iff (Tᴴ * T) hG.posSemidef.nonneg).2 hG.isUnit

private theorem sqrt_gram_sq (T : Matrix (Fin n) (Fin n) ℂ) :
    CFC.sqrt (Tᴴ * T) * CFC.sqrt (Tᴴ * T) = Tᴴ * T := by
  have hG : 0 ≤ Tᴴ * T :=
    (Matrix.posSemidef_conjTranspose_mul_self T).nonneg
  simpa only [pow_two] using CFC.sq_sqrt (Tᴴ * T) hG

private theorem sqrt_gram_conjTranspose (T : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.sqrt (Tᴴ * T))ᴴ = CFC.sqrt (Tᴴ * T) := by
  have hS : 0 ≤ CFC.sqrt (Tᴴ * T) := CFC.sqrt_nonneg (Tᴴ * T)
  exact (Matrix.LE.le.posSemidef hS).isHermitian.eq

/-- The polar factor has identity Gram matrix. -/
theorem polarUnitary_conjTranspose_mul (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T.det) : (polarUnitary T)ᴴ * polarUnitary T = 1 := by
  let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (Tᴴ * T)
  have hSdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).1 (polarSqrt_isUnit T hT)
  have hSL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSstar : Sᴴ = S := sqrt_gram_conjTranspose T
  have hSinvstar : (S⁻¹)ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hSstar]
  have hSsq : S * S = Tᴴ * T := sqrt_gram_sq T
  change (T * S⁻¹)ᴴ * (T * S⁻¹) = 1
  calc
    (T * S⁻¹)ᴴ * (T * S⁻¹) = S⁻¹ * (Tᴴ * T) * S⁻¹ := by
      simp only [Matrix.conjTranspose_mul, hSinvstar, Matrix.mul_assoc]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by
      rw [← hSsq]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSL, hSR, mul_one]

/-- A square polar factor with identity Gram matrix is unitary. -/
theorem polarUnitary_mul_conjTranspose (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T.det) : polarUnitary T * (polarUnitary T)ᴴ = 1 := by
  exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).1
    (polarUnitary_conjTranspose_mul T hT)

/-- The polar factor of an invertible intertwiner still intertwines the
orthogonal projections. -/
theorem polarUnitary_mul_projection (T p q : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit T.det) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hTp : T * p = q * T) :
    polarUnitary T * p = q * polarUnitary T := by
  let G : Matrix (Fin n) (Fin n) ℂ := Tᴴ * T
  let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt G
  have hpstar : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.isSelfAdjoint.star_eq
  have hqstar : qᴴ = q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hq.isSelfAdjoint.star_eq
  have hTstar : p * Tᴴ = Tᴴ * q := by
    have h := congrArg Matrix.conjTranspose hTp
    simpa only [Matrix.conjTranspose_mul, hpstar, hqstar] using h
  have hGcomm : G * p = p * G := by
    change (Tᴴ * T) * p = p * (Tᴴ * T)
    calc
      (Tᴴ * T) * p = Tᴴ * (T * p) := by rw [Matrix.mul_assoc]
      _ = Tᴴ * (q * T) := by rw [hTp]
      _ = (Tᴴ * q) * T := by rw [Matrix.mul_assoc]
      _ = (p * Tᴴ) * T := by rw [hTstar]
      _ = p * (Tᴴ * T) := by rw [Matrix.mul_assoc]
  have hScomm : S * p = p * S := by
    change CFC.sqrt G * p = p * CFC.sqrt G
    rw [CFC.sqrt_eq_cfc]
    exact (Commute.cfc_nnreal (show Commute G p from hGcomm) NNReal.sqrt).eq
  have hSdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).1 (polarSqrt_isUnit T hT)
  have hSL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSinvcomm : S⁻¹ * p = p * S⁻¹ := by
    calc
      S⁻¹ * p = (S⁻¹ * p) * (S * S⁻¹) := by rw [hSR, mul_one]
      _ = S⁻¹ * (p * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * p) * S⁻¹ := by rw [hScomm]
      _ = p * S⁻¹ := by rw [← Matrix.mul_assoc, hSL, one_mul]
  change (T * S⁻¹) * p = q * (T * S⁻¹)
  calc
    (T * S⁻¹) * p = (T * p) * S⁻¹ := by rw [Matrix.mul_assoc, hSinvcomm, ← Matrix.mul_assoc]
    _ = (q * T) * S⁻¹ := by rw [hTp]
    _ = q * (T * S⁻¹) := by rw [Matrix.mul_assoc]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
