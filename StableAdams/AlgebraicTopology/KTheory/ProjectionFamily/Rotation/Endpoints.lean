module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoints of the genuine projection rotation

The continuous cylinder family starts at the source projection in the first
block and ends at the target projection in the second block.  After finite
index reindexing, these are exactly the block projections used by K₀ cycles.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped ComplexOrder Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

@[simp] theorem rotationCos_zero : rotationCos (0 : unitInterval) = 1 := by
  simp [rotationCos]

@[simp] theorem rotationSin_zero : rotationSin (0 : unitInterval) = 0 := by
  simp [rotationSin]

@[simp] theorem rotationCos_one : rotationCos (1 : unitInterval) = 0 := by
  simp [rotationCos, Real.cos_pi_div_two]

@[simp] theorem rotationSin_one : rotationSin (1 : unitInterval) = 1 := by
  simp [rotationSin, Real.sin_pi_div_two]

/-- The rotation starts at the source projection, padded by zero. -/
theorem rotationSumFamily_zero
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationSumFamily e (x, 0) =
      Matrix.fromBlocks (p x) 0 0 (0 : Matrix (Fin n) (Fin n) ℂ) := by
  change rotationColumn (rotationCos 0) (rotationSin 0) (p x) (e.hom x) *
    (rotationColumn (rotationCos 0) (rotationSin 0) (p x) (e.hom x))ᴴ = _
  rw [rotationCos_zero, rotationSin_zero]
  exact rotationProjection_one_zero (p x) (e.hom x) (p.isStarProjection x)

/-- The rotation ends at the target projection, padded by zero. -/
theorem rotationSumFamily_one
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationSumFamily e (x, 1) =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 (q x) := by
  change rotationColumn (rotationCos 1) (rotationSin 1) (p x) (e.hom x) *
    (rotationColumn (rotationCos 1) (rotationSin 1) (p x) (e.hom x))ᴴ = _
  rw [rotationCos_one, rotationSin_one]
  exact rotationProjection_zero_one (p x) (e.hom x) (q x) (e.mul_adjoint x)

/-- The finite-matrix rotation starts at the actual K₀ block sum `p ⊞ 0`. -/
theorem rotationFamily_zero
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationFamily e (x, 0) =
      blockSum (p x) (0 : Matrix (Fin n) (Fin n) ℂ) := by
  change (rotationSumFamily e (x, 0)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm = _
  rw [rotationSumFamily_zero]
  rfl

/-- The finite-matrix rotation ends at `0 ⊞ q`. -/
theorem rotationFamily_one
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationFamily e (x, 1) =
      blockSum (0 : Matrix (Fin m) (Fin m) ℂ) (q x) := by
  change (rotationSumFamily e (x, 1)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm = _
  rw [rotationSumFamily_one]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
