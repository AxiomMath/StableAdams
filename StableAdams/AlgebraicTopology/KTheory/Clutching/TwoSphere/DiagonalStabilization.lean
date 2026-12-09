module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.AlignedFramesIdentityBlock
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.PowerLoopAdditivity
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.Reconstruction
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# All-rank diagonal stabilization of the S² loop projector

A scalar transition followed by a constant identity frame has the same
pointed reduced K₀ class as the scalar transition. This is proved directly
with the genuine aligned hemisphere frames and loop-projector recovery.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- The finite diagonal section is the one-dimensional diagonal section
plus a constant identity block. -/
theorem unitaryDiagonal_blockSum (n : ℕ) (z : Circle) :
    blockSum ((unitaryDiagonal 0 z).1)
      (1 : Matrix (Fin n) (Fin n) ℂ) = (unitaryDiagonal n z).1 := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) =
    Matrix.diagonal (fun _ => (1 : ℂ)) from (Matrix.diagonal_one).symm]
  simp only [unitaryDiagonal, blockSum, Matrix.fromBlocks_diagonal,
    Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    fin_cases j
    have hzero : Fin.castAdd n (0 : Fin 1) = (0 : Fin (1 + n)) := by
      apply Fin.ext
      rfl
    have hrev : finSumFinEquiv.symm (0 : Fin (1 + n)) =
        Sum.inl (0 : Fin 1) := by
      calc
        _ = finSumFinEquiv.symm (Fin.castAdd n (0 : Fin 1)) := by rw [hzero]
        _ = Sum.inl 0 := finSumFinEquiv_symm_apply_castAdd 0
    simp [unitaryDiagonalEntries, finSumFinEquiv_apply_left, hzero, hrev]
  | inr j =>
    have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + n)) := by
      intro h
      have hv := congrArg Fin.val h
      change 1 + j.val = 0 at hv
      omega
    simp [unitaryDiagonalEntries, hne]

/-- The actual rank-one rotation projector augmented with a trivial
rank-`n` family has an aligned finite clutching. -/
def scalarBlockedClutching (n : ℕ) (f : C(CircleOne, Circle)) :
    AlignedClutching
      ((loopSphereProjection
        (unitaryAdjointLoop (unitaryDiagonalLoop 0 f))).blockDirectSum
          (fullFamily SphereTwo n)) (1 + n) 0 :=
  (loopSphereAlignedClutching
    (unitaryAdjointLoop (unitaryDiagonalLoop 0 f))).blockFull n

/-- The augmented rank-one projector has exactly the desired U(1+n)
diagonal transition on the literal circle. -/
theorem scalarBlockedClutching_unitaryLoop (n : ℕ)
    (f : C(CircleOne, Circle)) :
    (scalarBlockedClutching n f).unitaryLoop = unitaryDiagonalLoop n f := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rw [scalarBlockedClutching,
    AlignedClutching.blockFull_unitaryLoop_matrix]
  have h := congrArg Subtype.val
    (DFunLike.congr_fun
      (loopSphereAlignedClutching_realizes_unitaryLoop
        (unitaryDiagonalLoop 0 f)) u)
  change ((loopSphereAlignedClutching
      (unitaryAdjointLoop (unitaryDiagonalLoop 0 f))).unitaryLoop u).1 =
      (unitaryDiagonalLoop 0 f u).1 at h
  rw [h]
  exact unitaryDiagonal_blockSum n (f u)

/-- Adding any finite constant diagonal block changes only the unreduced
rank: its large loop projector equals the scalar loop projector plus the
trivial rank-`n` family in actual projection-cycle K₀. -/
theorem loopSphereProjection_diagonal_toKZero (n : ℕ)
    (f : C(CircleOne, Circle)) :
    (loopSphereProjection
      (unitaryAdjointLoop (unitaryDiagonalLoop n f))).toKZero =
      (loopSphereProjection
        (unitaryAdjointLoop (unitaryDiagonalLoop 0 f))).toKZero +
        (fullFamily SphereTwo n).toKZero := by
  have h := (scalarBlockedClutching n f).toKZero_eq_loopSphereProjection
  rw [scalarBlockedClutching_unitaryLoop, blockDirectSum_fullZero] at h
  rw [ProjectionFamily.toKZero_blockDirectSum] at h
  exact h.symm

private theorem reducedPart_fullFamily_zero_local (n : ℕ) :
    KZeroSpace.reducedPart bottNorth (fullFamily SphereTwo n).toKZero = 0 := by
  apply Subtype.ext
  change (fullFamily SphereTwo n).toKZero -
      KZeroSpace.constant SphereTwo
        (KZeroSpace.pointEval bottNorth (fullFamily SphereTwo n).toKZero) = 0
  exact sub_eq_zero.mpr (fullFamily_toKZero_eq_constant n bottNorth)

/-- The all-rank diagonal power projector has the same pointed reduced
class as the rank-one transition-power projector. -/
theorem loopSphereProjection_diagonalPower_reducedPart (n : ℕ) (k : ℤ) :
    KZeroSpace.reducedPart bottNorth
      (loopSphereProjection
        (unitaryAdjointLoop
          (unitaryDiagonalLoop n (circleOnePowerLoop k)))).toKZero =
      transitionPowerClass k := by
  rw [loopSphereProjection_diagonal_toKZero]
  rw [map_add, reducedPart_fullFamily_zero_local, add_zero]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
