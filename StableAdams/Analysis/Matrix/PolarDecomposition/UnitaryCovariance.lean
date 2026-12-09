module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

namespace StableAdams.MatrixPolarDecomposition.PolarEquivariance

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def gramSqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)

def polarFactor (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * (gramSqrt A)⁻¹

def polarHomotopy (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  polarFactor A * ((1 - t) • gramSqrt A + t • (1 : Matrix ι ι ℂ))

private theorem fromBlocks_nonneg {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Matrix.fromBlocks A 0 0 B := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨Matrix.fromBlocks C 0 0 D, ?_⟩
  simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, hC, hD]

private theorem gramSqrt_isUnit (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    IsUnit (gramSqrt A) := by
  change IsUnit (CFC.sqrt (Aᴴ * A))
  have hGramUnit : IsUnit (Aᴴ * A) := by
    simpa only [Matrix.star_eq_conjTranspose] using hA.star.mul hA
  have hpsd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hdetNonneg : 0 ≤ (Aᴴ * A).det := Matrix.PosSemidef.det_nonneg hpsd
  have hdetNe : (Aᴴ * A).det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det (Aᴴ * A)).mp hGramUnit)
  have hReNonneg : 0 ≤ (Aᴴ * A).det.re := (Complex.nonneg_iff.mp hdetNonneg).1
  have hReNe : (Aᴴ * A).det.re ≠ 0 := by
    intro h
    apply hdetNe
    apply Complex.ext
    · exact h
    · exact (Complex.nonneg_iff.mp hdetNonneg).2.symm
  have hsqrtNe : RCLike.sqrt (Aᴴ * A).det ≠ 0 := by
    rw [RCLike.sqrt_of_nonneg hdetNonneg]
    intro h
    have hreal : Real.sqrt (Aᴴ * A).det.re = 0 := by
      have hr := congrArg Complex.re h
      simpa using hr
    exact hReNe ((Real.sqrt_eq_zero hReNonneg).mp hreal)
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [Matrix.PosSemidef.det_sqrt hpsd]
  exact isUnit_iff_ne_zero.mpr hsqrtNe

theorem gramSqrt_unitary_covariant (A U V : Matrix ι ι ℂ)
    (hA : IsUnit A) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    gramSqrt (U * A * V) = Vᴴ * gramSqrt A * V := by
  change CFC.sqrt ((U * A * V)ᴴ * (U * A * V)) =
    Vᴴ * CFC.sqrt (Aᴴ * A) * V
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hU
  have hV' : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hV
  have hVright : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp hV
  have hgram : (U * A * V)ᴴ * (U * A * V) = Vᴴ * (Aᴴ * A) * V := by
    calc
      (U * A * V)ᴴ * (U * A * V) =
          Vᴴ * (Aᴴ * (Uᴴ * U) * A) * V := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * (Aᴴ * A) * V := by rw [hU']; simp [Matrix.mul_assoc]
  have hroot : CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A) = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A)
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hroot_nonneg : 0 ≤ CFC.sqrt (Aᴴ * A) := CFC.sqrt_nonneg _
  rw [hgram]
  apply CFC.sqrt_unique
  · calc
      (Vᴴ * CFC.sqrt (Aᴴ * A) * V) * (Vᴴ * CFC.sqrt (Aᴴ * A) * V) =
          Vᴴ * (CFC.sqrt (Aᴴ * A) * (V * Vᴴ) * CFC.sqrt (Aᴴ * A)) * V := by
            simp [Matrix.mul_assoc]
      _ = Vᴴ * (CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A)) * V := by
        rw [hVright]
        simp [Matrix.mul_assoc]
      _ = Vᴴ * (Aᴴ * A) * V := by rw [hroot]
  · have hpsd : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
      Matrix.LE.le.posSemidef hroot_nonneg
    have hVunit : IsUnit V := by
      apply isUnit_iff_exists.mpr
      refine ⟨Vᴴ, ?_, ?_⟩
      · exact hVright
      · exact hV'
    have hconj : (Vᴴ * CFC.sqrt (Aᴴ * A) * V).PosSemidef :=
      (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hVunit).mpr hpsd
    exact hconj.nonneg

theorem polarFactor_unitary_covariant (A U V : Matrix ι ι ℂ)
    (hA : IsUnit A) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    polarFactor (U * A * V) = U * polarFactor A * V := by
  change (U * A * V) * (gramSqrt (U * A * V))⁻¹ =
    U * (A * (gramSqrt A)⁻¹) * V
  rw [gramSqrt_unitary_covariant A U V hA hU hV]
  let S := gramSqrt A
  have hSunit : IsUnit S := gramSqrt_isUnit A hA
  obtain ⟨T, hST, hTS⟩ := isUnit_iff_exists.mp hSunit
  have hSinv : S⁻¹ = T := Matrix.inv_eq_right_inv hST
  have hSright : S * S⁻¹ = 1 := by rw [hSinv]; exact hST
  have hVright : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp hV
  have hVleft : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hV
  have hinv : (Vᴴ * S * V)⁻¹ = Vᴴ * S⁻¹ * V := by
    apply Matrix.inv_eq_right_inv
    calc
      (Vᴴ * S * V) * (Vᴴ * S⁻¹ * V) =
          Vᴴ * (S * (V * Vᴴ) * S⁻¹) * V := by simp [Matrix.mul_assoc]
      _ = Vᴴ * (S * S⁻¹) * V := by rw [hVright]; simp only [Matrix.mul_one]
      _ = Vᴴ * V := by rw [hSright]; simp
      _ = 1 := hVleft
  rw [hinv]
  calc
    U * A * V * (Vᴴ * S⁻¹ * V) = U * A * (V * Vᴴ) * S⁻¹ * V := by
      simp only [← Matrix.mul_assoc]
    _ = U * (A * S⁻¹) * V := by rw [hVright]; simp [Matrix.mul_assoc]

theorem polarHomotopy_unitary_covariant (A U V : Matrix ι ι ℂ)
    (hA : IsUnit A) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (t : Set.Icc (0 : ℝ) 1) :
    polarHomotopy t (U * A * V) = U * polarHomotopy t A * V := by
  change polarFactor (U * A * V) *
      ((1 - (t : ℝ)) • gramSqrt (U * A * V) +
        (t : ℝ) • (1 : Matrix ι ι ℂ)) =
    U * (polarFactor A *
      ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1)) * V
  rw [polarFactor_unitary_covariant A U V hA hU hV,
    gramSqrt_unitary_covariant A U V hA hU hV]
  have hVright : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp hV
  have hVleft : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hV
  have hblend :
      (1 - (t : ℝ)) • (Vᴴ * gramSqrt A * V) +
          (t : ℝ) • (1 : Matrix ι ι ℂ) =
        Vᴴ * ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1) * V := by
    simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      smul_mul_assoc, hVleft, hVright]
  rw [hblend]
  calc
    U * polarFactor A * V * (Vᴴ *
        ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1) * V) =
        U * polarFactor A * (V * Vᴴ) *
          ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1) * V := by
            simp only [← Matrix.mul_assoc]
    _ = U * polarFactor A * ((1 - (t : ℝ)) • gramSqrt A +
        (t : ℝ) • 1) * V := by rw [hVright]; simp
    _ = U * (polarFactor A * ((1 - (t : ℝ)) • gramSqrt A +
        (t : ℝ) • 1)) * V := by simp [Matrix.mul_assoc]

theorem gramSqrt_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    gramSqrt (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (gramSqrt A) 0 0 (gramSqrt B) := by
  change CFC.sqrt ((Matrix.fromBlocks A 0 0 B)ᴴ *
      Matrix.fromBlocks A 0 0 B) =
    Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B))
  have hgram :
      (Matrix.fromBlocks A 0 0 B)ᴴ * Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
  rw [hgram]
  apply CFC.sqrt_unique
  · have hA : 0 ≤ Aᴴ * A :=
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    have hB : 0 ≤ Bᴴ * B :=
      (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
    have hsA : CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A) = Aᴴ * A :=
      CFC.sqrt_mul_sqrt_self (Aᴴ * A) hA
    have hsB : CFC.sqrt (Bᴴ * B) * CFC.sqrt (Bᴴ * B) = Bᴴ * B :=
      CFC.sqrt_mul_sqrt_self (Bᴴ * B) hB
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [hsA, hsB]
  · exact fromBlocks_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)

theorem polarFactor_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    polarFactor (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (polarFactor A) 0 0 (polarFactor B) := by
  change Matrix.fromBlocks A 0 0 B *
      (gramSqrt (Matrix.fromBlocks A 0 0 B))⁻¹ =
    Matrix.fromBlocks (A * (gramSqrt A)⁻¹) 0 0 (B * (gramSqrt B)⁻¹)
  have hSA : IsUnit (gramSqrt A) := gramSqrt_isUnit A hA
  have hSB : IsUnit (gramSqrt B) := gramSqrt_isUnit B hB
  rw [gramSqrt_fromBlocks, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff
    (gramSqrt A) 0 (gramSqrt B) (iff_of_true hSA hSB)]
  simp [Matrix.fromBlocks_multiply]

theorem polarHomotopy_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : IsUnit A) (hB : IsUnit B) (t : Set.Icc (0 : ℝ) 1) :
    polarHomotopy t (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (polarHomotopy t A) 0 0 (polarHomotopy t B) := by
  change polarFactor (Matrix.fromBlocks A 0 0 B) *
      ((1 - (t : ℝ)) • gramSqrt (Matrix.fromBlocks A 0 0 B) +
        (t : ℝ) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)) =
    Matrix.fromBlocks
      (polarFactor A * ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1))
      0 0
      (polarFactor B * ((1 - (t : ℝ)) • gramSqrt B + (t : ℝ) • 1))
  rw [polarFactor_fromBlocks A B hA hB, gramSqrt_fromBlocks A B]
  have hblend :
      (1 - (t : ℝ)) • Matrix.fromBlocks (gramSqrt A) 0 0 (gramSqrt B) +
          (t : ℝ) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
        Matrix.fromBlocks
          ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • 1)
          0 0
          ((1 - (t : ℝ)) • gramSqrt B + (t : ℝ) • 1) := by
    simp only [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add]
    simp
  rw [hblend]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero]

theorem gramSqrt_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    gramSqrt (Matrix.reindex e e A) = Matrix.reindex e e (gramSqrt A) := by
  change CFC.sqrt ((Matrix.reindex e e A)ᴴ * Matrix.reindex e e A) =
    Matrix.reindex e e (CFC.sqrt (Aᴴ * A))
  have hgram :
      (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A =
        Matrix.reindex e e (Aᴴ * A) := by
    have hm := map_mul (Matrix.reindexAlgEquiv ℝ ℂ e) Aᴴ A
    simpa only [Matrix.coe_reindexAlgEquiv, Matrix.conjTranspose_reindex]
      using hm.symm
  rw [hgram]
  have hsquare : CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A) = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A)
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  apply CFC.sqrt_unique
  · calc
      Matrix.reindex e e (CFC.sqrt (Aᴴ * A)) *
          Matrix.reindex e e (CFC.sqrt (Aᴴ * A)) =
          Matrix.reindex e e
            (CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A)) := by
              have hm := map_mul (Matrix.reindexAlgEquiv ℝ ℂ e)
                (CFC.sqrt (Aᴴ * A)) (CFC.sqrt (Aᴴ * A))
              simpa only [Matrix.coe_reindexAlgEquiv] using hm.symm
      _ = Matrix.reindex e e (Aᴴ * A) := by rw [hsquare]
  · have hsqrt_nonneg : 0 ≤ CFC.sqrt (Aᴴ * A) := CFC.sqrt_nonneg _
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsqrt_nonneg
    apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
    refine ⟨Matrix.reindex e e C, ?_⟩
    have hm := map_mul (Matrix.reindexAlgEquiv ℝ ℂ e) (star C) C
    calc
      Matrix.reindex e e (CFC.sqrt (Aᴴ * A)) =
          Matrix.reindex e e (star C * C) := by rw [hC]
      _ = star (Matrix.reindex e e C) * Matrix.reindex e e C := by
            simpa only [Matrix.coe_reindexAlgEquiv, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_reindex] using hm

theorem polarFactor_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (hA : IsUnit A) :
    polarFactor (Matrix.reindex e e A) = Matrix.reindex e e (polarFactor A) := by
  change Matrix.reindex e e A *
      (gramSqrt (Matrix.reindex e e A))⁻¹ =
    Matrix.reindex e e (A * (gramSqrt A)⁻¹)
  rw [gramSqrt_reindex, Matrix.inv_reindex]
  have hm := map_mul (Matrix.reindexAlgEquiv ℝ ℂ e) A ((gramSqrt A)⁻¹)
  simpa only [Matrix.coe_reindexAlgEquiv] using hm.symm

theorem polarHomotopy_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (hA : IsUnit A) (t : Set.Icc (0 : ℝ) 1) :
    polarHomotopy t (Matrix.reindex e e A) =
      Matrix.reindex e e (polarHomotopy t A) := by
  change polarFactor (Matrix.reindex e e A) *
      ((1 - (t : ℝ)) • gramSqrt (Matrix.reindex e e A) +
        (t : ℝ) • (1 : Matrix κ κ ℂ)) =
    Matrix.reindex e e
      (polarFactor A * ((1 - (t : ℝ)) • gramSqrt A +
        (t : ℝ) • (1 : Matrix ι ι ℂ)))
  rw [polarFactor_reindex e A hA, gramSqrt_reindex]
  have hblend :
      Matrix.reindex e e
        ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • (1 : Matrix ι ι ℂ)) =
      (1 - (t : ℝ)) • Matrix.reindex e e (gramSqrt A) +
        (t : ℝ) • (1 : Matrix κ κ ℂ) := by
    let E := Matrix.reindexAlgEquiv ℝ ℂ e
    have hE (M : Matrix ι ι ℂ) : E M = Matrix.reindex e e M := by
      exact congrFun (Matrix.coe_reindexAlgEquiv ℝ ℂ e) M
    calc
      Matrix.reindex e e
          ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • (1 : Matrix ι ι ℂ)) =
          E ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • (1 : Matrix ι ι ℂ)) :=
            (hE _).symm
      _ = E ((1 - (t : ℝ)) • gramSqrt A) +
          E ((t : ℝ) • (1 : Matrix ι ι ℂ)) := E.map_add _ _
      _ = (1 - (t : ℝ)) • E (gramSqrt A) + (t : ℝ) • E 1 := by simp
      _ = (1 - (t : ℝ)) • Matrix.reindex e e (gramSqrt A) +
          (t : ℝ) • (1 : Matrix κ κ ℂ) := by rw [hE]; simp
  rw [← hblend]
  have hm := map_mul (Matrix.reindexAlgEquiv ℝ ℂ e) (polarFactor A)
    ((1 - (t : ℝ)) • gramSqrt A + (t : ℝ) • (1 : Matrix ι ι ℂ))
  simpa only [Matrix.coe_reindexAlgEquiv] using hm.symm

end StableAdams.MatrixPolarDecomposition.PolarEquivariance
