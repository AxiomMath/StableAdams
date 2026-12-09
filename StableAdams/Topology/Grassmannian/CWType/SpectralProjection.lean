module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace StableAdams.SequentialMappingCone.GrassmannianNeighborhood

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

variable {N : ℕ}

def centered (A : Mat N) : Mat N := A + Aᴴ - 1

theorem centered_star (A : Mat N) : (centered A)ᴴ = centered A := by
  simp only [centered, conjTranspose_sub, conjTranspose_add, conjTranspose_conjTranspose,
    conjTranspose_one]
  rw [add_comm]

theorem continuous_centered : Continuous (centered : Mat N → Mat N) :=
  (continuous_id.add continuous_id.matrix_conjTranspose).sub continuous_const

def gap (N : ℕ) : Set (Mat N) := {A | IsUnit (centered A).det}

theorem isOpen_gap (N : ℕ) : IsOpen (gap N) := by
  change IsOpen {A : Mat N | IsUnit (centered A).det}
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne.preimage continuous_centered.matrix_det

theorem polar_hermitian (H : Mat N) (hH : Hᴴ = H) (hdet : IsUnit H.det) :
    (polarUnitary H)ᴴ = polarUnitary H := by
  let G := Hᴴ * H
  let S := CFC.sqrt G
  have hSstar : Sᴴ = S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)).isHermitian.eq
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp (polarSqrt_isUnit H hdet)
  have hSL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hGcomm : Commute G H := by
    change (Hᴴ * H) * H = H * (Hᴴ * H)
    rw [hH, Matrix.mul_assoc]
  have hScomm : S * H = H * S := by
    change CFC.sqrt G * H = H * CFC.sqrt G
    rw [CFC.sqrt_eq_cfc]
    exact (Commute.cfc_nnreal hGcomm NNReal.sqrt).eq
  have hIcomm : S⁻¹ * H = H * S⁻¹ := by
    calc
      S⁻¹ * H = (S⁻¹ * H) * (S * S⁻¹) := by rw [hSR, mul_one]
      _ = S⁻¹ * (H * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * H) * S⁻¹ := by rw [hScomm]
      _ = H * S⁻¹ := by rw [← Matrix.mul_assoc, hSL, one_mul]
  change (H * S⁻¹)ᴴ = H * S⁻¹
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, hSstar, hH, hIcomm]

def projection (A : Mat N) : Mat N := (1 / 2 : ℂ) • (1 + polarUnitary (centered A))

theorem projection_isStarProjection (A : Mat N) (hA : A ∈ gap N) :
    IsStarProjection (projection A) := by
  let U := polarUnitary (centered A)
  have hU : Uᴴ = U := polar_hermitian _ (centered_star A) hA
  have hUU : U * U = 1 := by
    have h := polarUnitary_conjTranspose_mul (centered A) hA
    rwa [hU] at h
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · change ((1/2 : ℂ) • (1 + U)) * ((1/2 : ℂ) • (1 + U)) = (1/2 : ℂ) • (1 + U)
    rw [smul_mul_smul]
    have he : (1 + U) * (1 + U) = (2 : ℂ) • (1 + U) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hUU, two_smul]
      abel
    rw [he, smul_smul]
    norm_num
  · change star ((1/2 : ℂ) • (1 + U)) = (1/2 : ℂ) • (1 + U)
    rw [star_smul, star_add, star_one, star_eq_conjTranspose, hU]
    norm_num

theorem continuous_projection_gap : Continuous fun A : gap N ↦ projection A.1 := by
  have hC : Continuous fun A : gap N ↦ centered A.1 := continuous_centered.comp continuous_subtype_val
  have hU := continuous_polarUnitary _ hC (fun A ↦ A.2)
  exact (continuous_const : Continuous fun _ : gap N ↦ (1 / 2 : ℂ)).smul
    (continuous_const.add hU)

theorem centered_projection_square (P : Mat N) (hP : IsStarProjection P) :
    centered P * centered P = 1 := by
  have hstar : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  rw [centered, hstar]
  calc
    (P + P - 1) * (P + P - 1) =
        P * P + P * P + P * P + P * P - P - P - P - P + 1 := by noncomm_ring
    _ = 1 := by rw [hP.isIdempotentElem.eq]; abel

theorem projection_mem_gap (P : Mat N) (hP : IsStarProjection P) : P ∈ gap N := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact ⟨⟨centered P, centered P, centered_projection_square P hP,
    centered_projection_square P hP⟩, rfl⟩

theorem projection_fixed (P : Mat N) (hP : IsStarProjection P) : projection P = P := by
  have hstar : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have hgram : (centered P)ᴴ * centered P = 1 := by
    rw [centered_star]
    exact centered_projection_square P hP
  have hp : polarUnitary (centered P) = centered P := by
    rw [polarUnitary, hgram, CFC.sqrt_one, inv_one, mul_one]
  rw [projection, hp, centered, hstar]
  have he : (1 : Mat N) + (P + P - 1) = (2 : ℂ) • P := by rw [two_smul]; abel
  rw [he, smul_smul]
  norm_num

end StableAdams.SequentialMappingCone.GrassmannianNeighborhood
