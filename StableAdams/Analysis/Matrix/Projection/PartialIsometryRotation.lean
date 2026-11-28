module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraic rotation of a rectangular partial isometry

A rectangular partial isometry `v : p ≃ q` produces a projection on the
orthogonal direct sum by rotating the column `(p, 0)` to `(0, v)`.  The two
rotation coefficients are self-conjugate and have squared norms summing to one.
The continuous path and its endpoint equations are built separately.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped ComplexOrder Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The column whose range projection rotates from the first summand to the
second summand. -/
def rotationColumn (c s : ℂ)
    (p : Matrix ι ι ℂ) (v : Matrix κ ι ℂ) :
    Matrix (ι ⊕ κ) ι ℂ :=
  Matrix.fromRows (c • p) (s • v)

/-- The Gram matrix of the rotation column is the source projection. -/
theorem rotationColumn_gram (c s : ℂ)
    (p : Matrix ι ι ℂ) (v : Matrix κ ι ℂ)
    (hp : IsStarProjection p) (hvp : vᴴ * v = p)
    (hc : star c = c) (hs : star s = s)
    (hcs : c * c + s * s = 1) :
    (rotationColumn c s p v)ᴴ * rotationColumn c s p v = p := by
  have hpadj : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.isSelfAdjoint.star_eq
  unfold rotationColumn
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hc, hs, hpadj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hp.isIdempotentElem.eq, hvp]
  rw [← add_smul, hcs, one_smul]

/-- The range projection of the rotation column is a genuine complex star
projection. -/
theorem isStarProjection_rotationColumn_mul_conjTranspose
    (c s : ℂ) (p : Matrix ι ι ℂ) (v : Matrix κ ι ℂ)
    (hp : IsStarProjection p) (hvp : vᴴ * v = p)
    (hc : star c = c) (hs : star s = s)
    (hcs : c * c + s * s = 1) :
    IsStarProjection
      (rotationColumn c s p v * (rotationColumn c s p v)ᴴ) := by
  let W := rotationColumn c s p v
  have hGram : Wᴴ * W = p :=
    rotationColumn_gram c s p v hp hvp hc hs hcs
  have hsupport : W * p = W :=
    rectangular_mul_sourceProjection W p hp hGram
  apply isStarProjection_iff'.mpr
  constructor
  · change (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ
    calc
      (W * Wᴴ) * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by
        simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hGram, hsupport]
  · change star (W * Wᴴ) = W * Wᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

/-- At the first endpoint the rotated range projection is `p` in the
first block and zero in the second. -/
theorem rotationProjection_one_zero
    (p : Matrix ι ι ℂ) (v : Matrix κ ι ℂ)
    (hp : IsStarProjection p) :
    rotationColumn 1 0 p v * (rotationColumn 1 0 p v)ᴴ =
      Matrix.fromBlocks p 0 0 (0 : Matrix κ κ ℂ) := by
  have hpadj : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.isSelfAdjoint.star_eq
  simp only [rotationColumn, one_smul, zero_smul]
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromRows_mul_fromCols]
  simp [hpadj, hp.isIdempotentElem.eq]

/-- At the second endpoint the rotated range projection is zero in the
first block and `q = vvᴴ` in the second. -/
theorem rotationProjection_zero_one
    (p : Matrix ι ι ℂ) (v : Matrix κ ι ℂ)
    (q : Matrix κ κ ℂ) (hvq : v * vᴴ = q) :
    rotationColumn 0 1 p v * (rotationColumn 0 1 p v)ᴴ =
      Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 q := by
  simp only [rotationColumn, zero_smul, one_smul]
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromRows_mul_fromCols]
  simp [hvq]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
