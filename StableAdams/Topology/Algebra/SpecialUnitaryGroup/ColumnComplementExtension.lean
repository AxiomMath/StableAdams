module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.TypeStar

@[expose] public section

set_option backward.privateInPublic true

/-!
# Unitary transport assembled from a unit column and complement frame

A partial isometry between orthogonal complements extends to a full unitary
matrix by adding the rank-one map between the selected unit columns.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnAssembly

open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def line (u : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec u (star u)
def columnTransfer (u v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec u (star v)

omit [DecidableEq ι] in
private theorem line_idempotent (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    line u * line u = line u := by
  simp [line, Matrix.vecMulVec_mul_vecMulVec, hu]

omit [DecidableEq ι] in
private theorem transfer_star_mul (u v : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (columnTransfer u v)ᴴ * columnTransfer u v = line v := by
  simp [columnTransfer, line,
    Matrix.vecMulVec_mul_vecMulVec, hu]

omit [DecidableEq ι] in
private theorem line_mul_transfer (u v : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    line u * columnTransfer u v = columnTransfer u v := by
  simp [line, columnTransfer, Matrix.vecMulVec_mul_vecMulVec, hu]

/-- A complement partial isometry plus the rank-one column transfer is unitary. -/
theorem columnTransfer_add_complement_unitary
    (u v : ι → ℂ) (hu : star u ⬝ᵥ u = 1)
    (W : Matrix ι ι ℂ)
    (hW₀ : Wᴴ * W = 1 - line v)
    (hW₁ : W * Wᴴ = 1 - line u) :
    columnTransfer u v + W ∈ Matrix.unitaryGroup ι ℂ := by
  let L := columnTransfer u v
  have hq : line u * line u = line u := line_idempotent u hu
  have hWstarq : Wᴴ * line u = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero Wᴴ (line u)).mp
    rw [Matrix.conjTranspose_conjTranspose, hW₁]
    rw [sub_mul, one_mul, hq, sub_self]
  have hcross : Wᴴ * L = 0 := by
    calc
      Wᴴ * L = Wᴴ * (line u * L) := by rw [line_mul_transfer u v hu]
      _ = (Wᴴ * line u) * L := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hWstarq, Matrix.zero_mul]
  have hcross' : Lᴴ * W = 0 := by
    have hs := congrArg Matrix.conjTranspose hcross
    simpa [Matrix.conjTranspose_mul] using hs
  have hL : Lᴴ * L = line v := transfer_star_mul u v hu
  have hgram : (L + W)ᴴ * (L + W) = 1 := by
    rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add,
      hL, hcross, hcross', hW₀]
    simp
  exact Matrix.mem_unitaryGroup_iff'.mpr hgram

/-- The assembled unitary carries the original unit column to the new one. -/
theorem columnTransfer_add_complement_mulVec
    (u v : ι → ℂ) (hv : star v ⬝ᵥ v = 1)
    (W : Matrix ι ι ℂ)
    (hW₀ : Wᴴ * W = 1 - line v) :
    (columnTransfer u v + W) *ᵥ v = u := by
  have hp : line v * line v = line v := line_idempotent v hv
  have hWp : W * line v = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero W (line v)).mp
    rw [hW₀, sub_mul, one_mul, hp, sub_self]
  have hpv : line v *ᵥ v = v := by
    simp [line, Matrix.vecMulVec_mulVec, hv]
  have hWv : W *ᵥ v = 0 := by
    calc
      W *ᵥ v = W *ᵥ (line v *ᵥ v) := by rw [hpv]
      _ = (W * line v) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hWp]; simp
  have hLv : columnTransfer u v *ᵥ v = u := by
    simp [columnTransfer, Matrix.vecMulVec_mulVec, hv]
  simp [Matrix.add_mulVec, hLv, hWv]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnAssembly
