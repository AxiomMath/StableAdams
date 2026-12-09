module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.Involution
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable swap conjugation of a full matrix supported on a projection

The full rectangular swap conjugates a matrix which fixes the complement
of its source projection to the corresponding target matrix.  This finite
block identity is the algebraic part of the transition-loop comparison.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily X (Fin m)} {Q : ProjectionFamily X (Fin n)}

/-- Conjugating a full source matrix by the stable rectangular swap places
its rectangular sandwich in the target block. -/
theorem stableSwapSum_conjugate_full
    (e : ProjectionIso P Q) (x : X)
    (F : Matrix (Fin m) (Fin m) ℂ)
    (hFl : (1 - P x) * F = 1 - P x)
    (hFr : F * (1 - P x) = 1 - P x) :
    stableSwapSum e x *
      Matrix.fromBlocks F 0 0 (1 : Matrix (Fin n) (Fin n) ℂ) *
        stableSwapSum e x =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (e.hom x * F * (e.hom x)ᴴ + (1 - Q x)) := by
  let v := e.hom x
  let p := P x
  let q := Q x
  have hvp : v * p = v :=
    rectangular_mul_sourceProjection v p (P.isStarProjection x) (e.adjoint_mul x)
  have hqv : q * v = v :=
    targetProjection_mul_rectangular v q (Q.isStarProjection x) (e.mul_adjoint x)
  have hpV : p * vᴴ = vᴴ := by
    have h := congrArg Matrix.conjTranspose hvp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show pᴴ = p from P.conjTranspose_eq x] using h
  have hVq : vᴴ * q = vᴴ := by
    have h := congrArg Matrix.conjTranspose hqv
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show qᴴ = q from Q.conjTranspose_eq x] using h
  have hcv : (1 - p) * vᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hpV, sub_self]
  have hvC : v * (1 - p) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hvp, sub_self]
  have hVc : vᴴ * (1 - q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hVq, sub_self]
  have hCv : (1 - q) * v = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hqv, sub_self]
  have hqC : (1 - q) * (1 - q) = 1 - q :=
    (Q.isStarProjection x).one_sub.isIdempotentElem.eq
  change Matrix.fromBlocks (1 - p) vᴴ v (1 - q) *
      Matrix.fromBlocks F 0 0 1 *
        Matrix.fromBlocks (1 - p) vᴴ v (1 - q) =
      Matrix.fromBlocks 1 0 0 (v * F * vᴴ + (1 - q))
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  have h00 : (1 - p) * F * (1 - p) + vᴴ * v = 1 := by
    rw [hFl, (P.isStarProjection x).one_sub.isIdempotentElem.eq,
      e.adjoint_mul]
    simp
  have h01 : (1 - p) * F * vᴴ + vᴴ * (1 - q) = 0 := by
    rw [hFl, hcv, hVc, add_zero]
  have h10 : v * F * (1 - p) + (1 - q) * v = 0 := by
    rw [Matrix.mul_assoc, hFr, hvC, hCv, add_zero]
  simp only [h00, h01, h10, hqC]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
