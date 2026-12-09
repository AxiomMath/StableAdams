module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.OfProjectionFamily
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.RieszAffinePath
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The ordinary positive projection loop as a genuine parametric unitary

The normalized pencil of an orthogonal projection is already unitary on the
complex circle. This gives a continuous finite unitary loop on the literal
Euclidean one-sphere without changing its matrix formula.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem circle_star_mul (z : Circle) :
    star (z : ℂ) * (z : ℂ) = 1 := by
  simp [← Circle.coe_inv_eq_conj]

private theorem circle_mul_star (z : Circle) :
    (z : ℂ) * star (z : ℂ) = 1 := by
  simp [← Circle.coe_inv_eq_conj]

private theorem positiveProjectionMatrix_unitary {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ)
    (hself : Pᴴ = P) (hsq : P * P = P) (z : Circle) :
    ((z : ℂ) • P + (1 - P))ᴴ * ((z : ℂ) • P + (1 - P)) = 1 ∧
      ((z : ℂ) • P + (1 - P)) *
        ((z : ℂ) • P + (1 - P))ᴴ = 1 := by
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - P
  have hQself : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_sub, hself]
  have hPQ : P * Q = 0 := by
    dsimp [Q]
    rw [mul_sub, mul_one, hsq]
    abel
  have hQP : Q * P = 0 := by
    dsimp [Q]
    rw [sub_mul, one_mul, hsq]
    abel
  have hQQ : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hsq]; abel
  have hstar : ((z : ℂ) • P + Q)ᴴ = star (z : ℂ) • P + Q := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hself, hQself]
  constructor
  · change ((z : ℂ) • P + Q)ᴴ * ((z : ℂ) • P + Q) = 1
    rw [hstar]
    simp only [add_mul, mul_add, smul_mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hsq, hPQ, hQP, hQQ, smul_zero,
      zero_add, add_zero, circle_star_mul z, one_smul]
    change P + (1 - P) = 1
    abel
  · change ((z : ℂ) • P + Q) * ((z : ℂ) • P + Q)ᴴ = 1
    rw [hstar]
    simp only [add_mul, mul_add, smul_mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hsq, hPQ, hQP, hQQ, smul_zero,
      zero_add, add_zero, circle_mul_star z, one_smul]
    change P + (1 - P) = 1
    abel

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The genuine continuous unitary loop `zP+(1-P)` for any finite orthogonal
projection family. -/
def positiveProjectionUnitaryLoop (P : ProjectionFamily X (Fin n)) :
    C(X × CircleOne, UnitaryMatrices n) :=
  normalizedPencilPolarLoop (projectionFamilyCoefficient X P)
    (projectionFamilyPencilUnit X P)

/-- Polar normalization fixes the already unitary projection pencil. -/
theorem positiveProjectionUnitaryLoop_apply
    (P : ProjectionFamily X (Fin n)) (x : X) (u : CircleOne) :
    (positiveProjectionUnitaryLoop P (x, u)).1 =
      ((complexCircleToCircleOne.symm u : Circle) : ℂ) • P x + (1 - P x) := by
  let z : Circle := complexCircleToCircleOne.symm u
  have hself : (P x)ᴴ = P x := P.conjTranspose_eq x
  have hsq : P x * P x = P x := P.mul_self x
  have hunit := positiveProjectionMatrix_unitary (P x) hself hsq z
  change StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
    (1 + ((z : ℂ) - 1) • P x) = _
  have heq : 1 + ((z : ℂ) - 1) • P x =
      (z : ℂ) • P x + (1 - P x) := by module
  rw [heq]
  change StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
    ((z : ℂ) • P x + (1 - P x)) = (z : ℂ) • P x + (1 - P x)
  unfold StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
  rw [hunit.1, CFC.sqrt_one]
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
