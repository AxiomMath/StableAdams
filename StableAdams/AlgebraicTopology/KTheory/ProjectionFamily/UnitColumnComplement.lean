module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projection onto the orthogonal complement of a continuous unit column

A continuous family of complex unit columns gives a continuous rank-one
projection `v vᴴ`. Its complementary finite projection family has the
same ambient dimension and will admit an unstabilized frame over a
compact contractible disk.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped Matrix

variable {X : Type*} [TopologicalSpace X]

/-- The rank-one orthogonal projection onto a continuous complex unit
column, with the column represented as a function on finite indices. -/
def unitColumnProjection (n : ℕ)
    (f : C(X, Fin (1 + n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1) :
    ProjectionFamily X (Fin (1 + n)) where
  toFun x := Matrix.vecMulVec (f x) (star (f x))
  continuous_toFun := by
    have hs : Continuous (fun x : X => star (f x)) :=
      continuous_star.comp f.continuous
    exact f.continuous.matrix_vecMulVec hs
  isProjection x := by
    apply isStarProjection_iff'.mpr
    constructor
    · rw [Matrix.vecMulVec_mul_vecMulVec, hf x, one_smul]
    · rw [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_vecMulVec]
      simp

/-- The orthogonal complement of the continuous unit-column line. -/
def unitColumnComplement (n : ℕ)
    (f : C(X, Fin (1 + n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1) :
    ProjectionFamily X (Fin (1 + n)) :=
  (unitColumnProjection n f hf).complement

@[simp] theorem unitColumnComplement_apply (n : ℕ)
    (f : C(X, Fin (1 + n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1) (x : X) :
    unitColumnComplement n f hf x =
      1 - Matrix.vecMulVec (f x) (star (f x)) := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
