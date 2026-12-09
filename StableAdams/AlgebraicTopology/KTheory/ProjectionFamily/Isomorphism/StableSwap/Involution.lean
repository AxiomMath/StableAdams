module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A full stable swap from a rectangular finite projection isomorphism

A rectangular partial isometry `v : P ≅ Q` yields a self-adjoint full
unitary on the direct sum of the two ambient spaces. It carries `P ⊕ 0`
to `0 ⊕ Q` by conjugation. The pointwise algebra is kept separate from
continuity and from any matrix-loop index claim.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily X (Fin m)}
variable {Q : ProjectionFamily X (Fin n)}

/-- The full self-adjoint stable swap on the sum of two finite axes. -/
def stableSwapSum (e : ProjectionIso P Q) (x : X) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - P x) (e.hom x)ᴴ (e.hom x) (1 - Q x)

/-- The rectangular stable swap squares to the full identity. -/
theorem stableSwapSum_mul_self (e : ProjectionIso P Q) (x : X) :
    stableSwapSum e x * stableSwapSum e x = 1 := by
  let v := e.hom x
  let p := P x
  let q := Q x
  have hvp : v * p = v :=
    rectangular_mul_sourceProjection v p (P.isStarProjection x) (e.adjoint_mul x)
  have hqv : q * v = v :=
    targetProjection_mul_rectangular v q (Q.isStarProjection x) (e.mul_adjoint x)
  have hpstar : pᴴ = p := P.conjTranspose_eq x
  have hqstar : qᴴ = q := Q.conjTranspose_eq x
  have hpV : p * vᴴ = vᴴ := by
    have h := congrArg Matrix.conjTranspose hvp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hpstar] using h
  have hVq : vᴴ * q = vᴴ := by
    have h := congrArg Matrix.conjTranspose hqv
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hqstar] using h
  have h00 : (1 - p) * (1 - p) + vᴴ * v = 1 := by
    rw [(P.isStarProjection x).one_sub.isIdempotentElem.eq, e.adjoint_mul]
    simp
  have h01 : (1 - p) * vᴴ + vᴴ * (1 - q) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hpV, Matrix.mul_sub, Matrix.mul_one, hVq]
    simp
  have h10 : v * (1 - p) + (1 - q) * v = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hvp, Matrix.sub_mul, Matrix.one_mul, hqv]
    simp
  have h11 : v * vᴴ + (1 - q) * (1 - q) = 1 := by
    rw [(Q.isStarProjection x).one_sub.isIdempotentElem.eq, e.mul_adjoint]
    simp
  change Matrix.fromBlocks (1 - p) vᴴ v (1 - q) *
    Matrix.fromBlocks (1 - p) vᴴ v (1 - q) = 1
  rw [Matrix.fromBlocks_multiply]
  simp only [h00, h01, h10, h11, Matrix.fromBlocks_one]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
