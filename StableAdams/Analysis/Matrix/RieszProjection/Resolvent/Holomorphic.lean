module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Holomorphicity of the nonnormal finite normalized-pencil resolvent

The matrix inverse in Mathlib is given by adjugate divided by determinant.
On the open set of invertible pencils it coincides with the ring inverse,
which is complex differentiable in the finite matrix Banach algebra.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The normalized pencil is holomorphic as a finite matrix-valued function. -/
theorem differentiableAt_normalizedPencil
    (A : Matrix κ κ ℂ) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => 1 + (w - 1) • A) z := by
  fun_prop

/-- Its inverse is holomorphic wherever the normalized pencil is invertible. -/
theorem differentiableAt_normalizedPencil_inv
    (A : Matrix κ κ ℂ) (z : ℂ)
    (h : IsUnit (1 + (z - 1) • A)) :
    DifferentiableAt ℂ (fun w : ℂ => (1 + (w - 1) • A)⁻¹) z := by
  have hi : DifferentiableAt ℂ
      (fun w : ℂ => Ring.inverse (1 + (w - 1) • A)) z :=
    (differentiableAt_normalizedPencil A z).inverse h
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hi

/-- The normalized resolvent itself is holomorphic at every invertible
pencil point, without a normality condition on the coefficient. -/
theorem differentiableAt_normalizedPencil_resolvent
    (A : Matrix κ κ ℂ) (z : ℂ)
    (h : IsUnit (1 + (z - 1) • A)) :
    DifferentiableAt ℂ
      (fun w : ℂ => (1 + (w - 1) • A)⁻¹ * A) z :=
  (differentiableAt_normalizedPencil_inv A z h).mul_const A

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
