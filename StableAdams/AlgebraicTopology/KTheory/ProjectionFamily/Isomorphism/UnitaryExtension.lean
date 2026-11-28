module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Extending a partial-isometry automorphism to a full unitary matrix

An automorphism of one finite projection family is a partial isometry on
its range. Add the identity on the orthogonal complement to obtain a
continuous family of invertible matrices on the original finite ambient
space, even when the projection rank varies over the base.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix ComplexOrder

private theorem partialIso_add_complement_unitary {n : ℕ}
    (P U : Matrix (Fin n) (Fin n) ℂ)
    (hP : IsStarProjection P)
    (hUstarU : Uᴴ * U = P) (hUUstar : U * Uᴴ = P) :
    (U + (1 - P))ᴴ * (U + (1 - P)) = 1 ∧
      (U + (1 - P)) * (U + (1 - P))ᴴ = 1 := by
  have hPstar : Pᴴ = P := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hP.isSelfAdjoint.star_eq
  have hCstar : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPstar]
  have hPC : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hCC : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have hUC : U * (1 - P) = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero U (1 - P)).mp
    rw [hUstarU]
    exact hPC
  have hUstarC : Uᴴ * (1 - P) = 0 := by
    apply (Matrix.self_mul_conjTranspose_mul_eq_zero U (1 - P)).mp
    rw [hUUstar]
    exact hPC
  have hCU : (1 - P) * U = 0 := by
    have h := congrArg Matrix.conjTranspose hUstarC
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, hCstar] using h
  have hCUstar : (1 - P) * Uᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hUC
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, hCstar] using h
  constructor
  · rw [Matrix.conjTranspose_add, hCstar]
    simp only [add_mul, mul_add, hUstarU, hUstarC, hCU, hCC,
      add_zero, zero_add]
    abel
  · rw [Matrix.conjTranspose_add, hCstar]
    simp only [add_mul, mul_add, hUUstar, hUC, hCUstar, hCC,
      add_zero, zero_add]
    abel

namespace ProjectionIso

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {p : ProjectionFamily X (Fin n)}

/-- Extend a finite projection automorphism by the identity on its
orthogonal complement. -/
def fullUnitaryMatrix (e : ProjectionIso p p) :
    C(X, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun x => e.hom x + (1 - p x),
    e.continuous_hom.add (continuous_const.sub p.continuous)⟩

/-- The extended matrix is unitary at every base point. -/
theorem fullUnitaryMatrix_unitary (e : ProjectionIso p p) (x : X) :
    (e.fullUnitaryMatrix x)ᴴ * e.fullUnitaryMatrix x = 1 ∧
      e.fullUnitaryMatrix x * (e.fullUnitaryMatrix x)ᴴ = 1 :=
  partialIso_add_complement_unitary (p x) (e.hom x)
    (p.isStarProjection x) (e.adjoint_mul x) (e.mul_adjoint x)

/-- The extended continuous matrix family is pointwise invertible. -/
theorem fullUnitaryMatrix_isUnit (e : ProjectionIso p p) (x : X) :
    IsUnit (e.fullUnitaryMatrix x) := by
  exact isUnit_iff_exists_inv.mpr
    ⟨(e.fullUnitaryMatrix x)ᴴ, (e.fullUnitaryMatrix_unitary x).2⟩

end ProjectionIso
end StableAdams.SphereKTheory.ComplexTopologicalKTheory
