module

public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite-dimensional polar strong deformation retraction

The polar retraction `GL n → U n` and the straight-line deformation of the
positive Gram square root to the identity, bundled in the `Units` and
`unitary` topologies.
-/

noncomputable section

namespace StableAdams.PolarDeformationRetraction

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The Gram square root of a unitary matrix is the identity. -/
theorem sqrt_gram_unitary (u : U n) :
    CFC.sqrt ((u : Mat n)ᴴ * (u : Mat n)) = 1 := by
  rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, CFC.sqrt_one]

/-- The polar factor of a unitary matrix is the matrix itself. -/
theorem polarUnitary_unitary (u : U n) : polarUnitary (u : Mat n) = (u : Mat n) := by
  rw [polarUnitary, sqrt_gram_unitary, inv_one, Matrix.mul_one]

/-- A map into matrix units is continuous as soon as its underlying matrix is:
the inverse coordinate is the nonsingular inverse, continuous at each unit. -/
theorem continuous_units_of_continuous_val {X : Type*} [TopologicalSpace X]
    {f : X → MatrixUnits n} (hf : Continuous fun x ↦ (f x : Mat n)) : Continuous f := by
  refine Units.continuous_iff.mpr ⟨hf, ?_⟩
  have hinv : (fun x ↦ ((f x)⁻¹ : MatrixUnits n).val) = fun x ↦ (f x : Mat n)⁻¹ := by
    funext x
    exact Matrix.coe_units_inv (f x)
  rw [hinv]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hdet : IsUnit (f x : Mat n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (f x).isUnit
  have hInvAt : ContinuousAt (fun A : Mat n ↦ A⁻¹) (f x : Mat n) :=
    continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using
        NormedField.continuousAt_inv.mpr (isUnit_iff_ne_zero.mp hdet))
  exact ContinuousAt.comp (g := fun A : Mat n ↦ A⁻¹) (f := fun x ↦ (f x : Mat n))
    hInvAt hf.continuousAt

/-- The continuous matrix family underlying `GL n`. -/
def unitsVal (n : ℕ) : C(MatrixUnits n, Mat n) := ⟨Units.val, Units.continuous_val⟩

/-- The polar retraction `GL n → U n`. -/
def polarRetraction (n : ℕ) : C(MatrixUnits n, U n) where
  toFun a := ⟨polarUnitary (a : Mat n), by
    have hdet : IsUnit (a : Mat n).det := (Matrix.isUnit_iff_isUnit_det _).mp a.isUnit
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨polarUnitary_conjTranspose_mul _ hdet, polarUnitary_mul_conjTranspose _ hdet⟩⟩
  continuous_toFun :=
    (continuous_polarUnitary _ Units.continuous_val fun a ↦
      (Matrix.isUnit_iff_isUnit_det _).mp a.isUnit).subtype_mk _

/-- The polar deformation `I × GL n → GL n`. -/
def polarHomotopy (n : ℕ) : C(I × MatrixUnits n, MatrixUnits n) where
  toFun p := (matrixConstantPolarBlend_isUnit (unitsVal n) (fun a ↦ a.isUnit) (p.2, p.1)).unit
  continuous_toFun := continuous_units_of_continuous_val
    ((matrixConstantPolarBlend (unitsVal n) fun a ↦ a.isUnit).continuous.comp continuous_swap)

theorem polarHomotopy_val (t : I) (a : MatrixUnits n) :
    (polarHomotopy n (t, a) : Mat n) =
      matrixConstantPolarBlend (unitsVal n) (fun a ↦ a.isUnit) (a, t) := rfl

theorem polarDeformation_exists (n : ℕ) : Nonempty (PolarDeformation n) := by
  refine ⟨{
    polar_fixed := polarUnitary_unitary
    blend_fixed := fun u t ↦ ?_
    gram_posDef := fun a ↦
      matrixGramSqrtFamily_posDef (ContinuousMap.const PUnit (a : Mat n))
        (fun _ ↦ a.isUnit) PUnit.unit
    inclusion_continuous := ?_
    retraction := polarRetraction n
    retraction_formula := fun _ ↦ rfl
    retracts := fun u ↦ Subtype.ext (polarUnitary_unitary u)
    homotopy := polarHomotopy n
    homotopy_formula := fun _ _ ↦ rfl
    at_zero := fun a ↦ Units.ext ?_
    at_one := fun a ↦ Units.ext ?_
    fixed := fun t u ↦ Units.ext ?_ }⟩
  · change polarUnitary (u : Mat n) *
      ((1 - (t : ℝ)) • CFC.sqrt ((u : Mat n)ᴴ * (u : Mat n)) + (t : ℝ) • 1) = _
    rw [sqrt_gram_unitary, polarUnitary_unitary, ← add_smul, sub_add_cancel, one_smul,
      Matrix.mul_one]
  · refine continuous_units_of_continuous_val ?_
    exact continuous_subtype_val
  · rw [polarHomotopy_val]
    exact matrixConstantPolarBlend_zero _ _ a
  · rw [polarHomotopy_val]
    exact matrixConstantPolarBlend_one _ _ a
  · rw [polarHomotopy_val]
    change polarUnitary (u : Mat n) *
      ((1 - (t : ℝ)) • CFC.sqrt ((u : Mat n)ᴴ * (u : Mat n)) + (t : ℝ) • 1) = _
    rw [sqrt_gram_unitary, polarUnitary_unitary, ← add_smul, sub_add_cancel, one_smul,
      Matrix.mul_one]
    rfl

end StableAdams.PolarDeformationRetraction
