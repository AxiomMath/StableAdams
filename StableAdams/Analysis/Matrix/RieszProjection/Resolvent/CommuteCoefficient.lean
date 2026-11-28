module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointwise commutation for the normalized finite matrix resolvent

The coefficient of `1+(z-1)A` commutes with its inverse and hence with
its contour integrand whenever the pencil is invertible. This is the
algebraic prerequisite for commutation of the parametric spectral index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The coefficient commutes with the inverse of each invertible normalized
pencil. The coefficient matrix need not be normal or idempotent. -/
theorem normalizedPencil_inv_commute_coefficient
    (A : Matrix κ κ ℂ) (z : ℂ)
    (h : IsUnit (1 + (z - 1) • A)) :
    (1 + (z - 1) • A)⁻¹ * A = A * (1 + (z - 1) • A)⁻¹ := by
  let P : Matrix κ κ ℂ := 1 + (z - 1) • A
  haveI : Invertible P := h.invertible
  have hc : Commute A P :=
    (Commute.one_right A).add_right ((Commute.refl A).smul_right (z - 1))
  have hci : Commute A (⅟P) := hc.invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hci
  exact hci.eq.symm

/-- The unnormalized angular resolvent integrand commutes with its finite
matrix coefficient at every invertible boundary point. -/
theorem normalizedPencil_integrand_commute_coefficient
    (A : Matrix κ κ ℂ) (z w : ℂ)
    (h : IsUnit (1 + (z - 1) • A)) :
    A * (w • ((1 + (z - 1) • A)⁻¹ * A)) =
      (w • ((1 + (z - 1) • A)⁻¹ * A)) * A := by
  have hci : Commute A ((1 + (z - 1) • A)⁻¹) :=
    (normalizedPencil_inv_commute_coefficient A z h).symm
  exact ((hci.mul_right (Commute.refl A)).smul_right w).eq


/-- The finite-matrix resolvent identity for the normalized pencil. It is
valid for arbitrary complex matrices and both invertible pencil values. -/
theorem normalizedPencil_resolvent_sub
    (A : Matrix κ κ ℂ) (z w : ℂ)
    (hz : IsUnit (1 + (z - 1) • A))
    (hw : IsUnit (1 + (w - 1) • A)) :
    (1 + (z - 1) • A)⁻¹ * A - (1 + (w - 1) • A)⁻¹ * A =
      (w - z) • (((1 + (z - 1) • A)⁻¹ * A) *
        ((1 + (w - 1) • A)⁻¹ * A)) := by
  let Pz : Matrix κ κ ℂ := 1 + (z - 1) • A
  let Pw : Matrix κ κ ℂ := 1 + (w - 1) • A
  have hunit : IsUnit Pz ↔ IsUnit Pw := ⟨fun _ => hw, fun _ => hz⟩
  have hdiff : Pw - Pz = (w - z) • A := by
    dsimp [Pz, Pw]
    module
  change Pz⁻¹ * A - Pw⁻¹ * A =
    (w - z) • ((Pz⁻¹ * A) * (Pw⁻¹ * A))
  calc
    Pz⁻¹ * A - Pw⁻¹ * A = (Pz⁻¹ - Pw⁻¹) * A := (sub_mul ..).symm
    _ = (Pz⁻¹ * (Pw - Pz) * Pw⁻¹) * A := by rw [Matrix.inv_sub_inv hunit]
    _ = (w - z) • ((Pz⁻¹ * A) * (Pw⁻¹ * A)) := by
      rw [hdiff]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
