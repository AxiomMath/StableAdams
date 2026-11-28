module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polar deformation of a parameter-dependent constant matrix factor

An invertible factor `C(x)` is deformed through invertible matrices to its
unitary polar factor. Multiplication by an invertible circle loop preserves
invertibility throughout the deformation.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Continuous positive square root of the Gram matrix of a finite matrix
family. -/
def matrixGramSqrtFamily
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) :
    C(X, Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨fun x => CFC.sqrt ((C x)ᴴ * C x), ?_⟩
  have hG : Continuous (fun x : X => (C x)ᴴ * C x) :=
    C.continuous.matrix_conjTranspose.matrix_mul C.continuous
  exact (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ)).comp_continuous hG
    (fun x => (Matrix.posSemidef_conjTranspose_mul_self (C x)).nonneg)

/-- The Gram square root is positive definite when the original family is
invertible. -/
theorem matrixGramSqrtFamily_posDef
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x)) (x : X) :
    (matrixGramSqrtFamily C x).PosDef := by
  have hnonneg : 0 ≤ matrixGramSqrtFamily C x :=
    CFC.sqrt_nonneg ((C x)ᴴ * C x)
  have hpsd : (matrixGramSqrtFamily C x).PosSemidef :=
    Matrix.LE.le.posSemidef hnonneg
  have hdet : IsUnit (C x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hC x)
  have hunit : IsUnit (matrixGramSqrtFamily C x) :=
    polarSqrt_isUnit (C x) hdet
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- Recomposition of an invertible matrix from its polar factor and Gram
square root. -/
theorem polarUnitary_mul_matrixGramSqrtFamily
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x)) (x : X) :
    polarUnitary (C x) * matrixGramSqrtFamily C x = C x := by
  have hdet : IsUnit (C x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hC x)
  have hSdet : IsUnit (matrixGramSqrtFamily C x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (polarSqrt_isUnit (C x) hdet)
  change (C x * (matrixGramSqrtFamily C x)⁻¹) *
    matrixGramSqrtFamily C x = C x
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one]

/-- The polar factor of an invertible matrix is itself a matrix unit. -/
theorem polarUnitary_isUnit
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : IsUnit T) :
    IsUnit (polarUnitary T) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  exact isUnit_iff_exists.mpr ⟨(polarUnitary T)ᴴ,
    polarUnitary_mul_conjTranspose T hdet,
    polarUnitary_conjTranspose_mul T hdet⟩

/-- The polar interpolation is the polar unitary times a positive convex
blend of the Gram square root and the identity. -/
def matrixConstantPolarBlend
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x)) :
    C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin n) (Fin n) ℂ) := by
  let q : C(X × Set.Icc (0 : ℝ) 1, X) := ⟨Prod.fst, continuous_fst⟩
  let t : C(X × Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p => (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let R : C(X, Matrix (Fin n) (Fin n) ℂ) :=
    ⟨fun x => polarUnitary (C x),
      continuous_polarUnitary C C.continuous
        (fun x => (Matrix.isUnit_iff_isUnit_det _).mp (hC x))⟩
  exact (R.comp q) *
    ((1 - t) • (matrixGramSqrtFamily C).comp q +
      t • (1 : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin n) (Fin n) ℂ)))

@[simp] theorem matrixConstantPolarBlend_apply
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x))
    (p : X × Set.Icc (0 : ℝ) 1) :
    matrixConstantPolarBlend C hC p =
      polarUnitary (C p.1) *
        ((1 - (p.2 : ℝ)) • matrixGramSqrtFamily C p.1 +
          (p.2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl

/-- Every point of the polar interpolation is invertible. -/
theorem matrixConstantPolarBlend_isUnit
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x))
    (p : X × Set.Icc (0 : ℝ) 1) :
    IsUnit (matrixConstantPolarBlend C hC p) := by
  rw [matrixConstantPolarBlend_apply]
  have ht0 : 0 ≤ (p.2 : ℝ) := p.2.property.1
  have ht1 : (p.2 : ℝ) ≤ 1 := p.2.property.2
  have hS : (matrixGramSqrtFamily C p.1).PosDef :=
    matrixGramSqrtFamily_posDef C hC p.1
  have hblend :
      ((1 - (p.2 : ℝ)) • matrixGramSqrtFamily C p.1 +
        (p.2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    by_cases hlt : (p.2 : ℝ) < 1
    · exact (hS.smul (sub_pos.mpr hlt)).add_posSemidef
        (Matrix.PosSemidef.one.smul ht0)
    · have heq : (p.2 : ℝ) = 1 := le_antisymm ht1 (le_of_not_gt hlt)
      rw [heq]
      simpa using (Matrix.PosDef.one :
        (1 : Matrix (Fin n) (Fin n) ℂ).PosDef)
  exact (polarUnitary_isUnit (C p.1) (hC p.1)).mul hblend.isUnit

@[simp] theorem matrixConstantPolarBlend_zero
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x)) (x : X) :
    matrixConstantPolarBlend C hC (x, ⟨0, by norm_num⟩) = C x := by
  rw [matrixConstantPolarBlend_apply]
  simp only [sub_zero, zero_smul, add_zero, one_smul]
  exact polarUnitary_mul_matrixGramSqrtFamily C hC x

@[simp] theorem matrixConstantPolarBlend_one
    (C : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ x, IsUnit (C x)) (x : X) :
    matrixConstantPolarBlend C hC (x, ⟨1, by norm_num⟩) =
      polarUnitary (C x) := by
  rw [matrixConstantPolarBlend_apply]
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
