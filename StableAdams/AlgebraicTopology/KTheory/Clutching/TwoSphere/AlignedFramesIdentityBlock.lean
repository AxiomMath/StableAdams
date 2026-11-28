module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSumFull
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.AlignedFrames
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Stabilize an aligned sphere clutching by a full identity block

The rank-one loop projector has one-dimensional upper and lower frames.
Adding a fixed full family in rank `n` makes their exact transition the
block-diagonal finite unitary loop on rank `1+n`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {m r : ℕ} {p : ProjectionFamily SphereTwo (Fin m)}

private def AlignedClutching.upperIsoZero
    (c : AlignedClutching p r 0) :
    ProjectionIso (upperRestriction p) (fullFamily Upper r) where
  hom := c.upper.hom
  continuous_hom := c.upper.continuous_hom
  adjoint_mul y := by
    simpa only [blockDirectSum_fullZero] using c.upper.adjoint_mul y
  mul_adjoint y := by
    simpa only [Nat.add_zero] using c.upper.mul_adjoint y

private def AlignedClutching.lowerIsoZero
    (c : AlignedClutching p r 0) :
    ProjectionIso (lowerRestriction p) (fullFamily Lower r) where
  hom := c.lower.hom
  continuous_hom := c.lower.continuous_hom
  adjoint_mul y := by
    simpa only [blockDirectSum_fullZero] using c.lower.adjoint_mul y
  mul_adjoint y := by
    simpa only [Nat.add_zero] using c.lower.mul_adjoint y

/-- Add the same full identity block to both genuine hemisphere frames. -/
def AlignedClutching.blockFull
    (c : AlignedClutching p r 0) (n : ℕ) :
    AlignedClutching (p.blockDirectSum (fullFamily SphereTwo n)) (r + n) 0 where
  upper := {
    hom := ((c.upperIsoZero).blockFull n).hom
    continuous_hom := ((c.upperIsoZero).blockFull n).continuous_hom
    adjoint_mul y := by
      simpa only [blockDirectSum_fullZero, Nat.add_zero,
        upperRestriction, ProjectionFamily.pullback_blockDirectSum,
        fullFamily_pullback] using ((c.upperIsoZero).blockFull n).adjoint_mul y
    mul_adjoint y := by
      simpa only [Nat.add_zero] using ((c.upperIsoZero).blockFull n).mul_adjoint y
  }
  lower := {
    hom := ((c.lowerIsoZero).blockFull n).hom
    continuous_hom := ((c.lowerIsoZero).blockFull n).continuous_hom
    adjoint_mul y := by
      simpa only [blockDirectSum_fullZero, Nat.add_zero,
        lowerRestriction, ProjectionFamily.pullback_blockDirectSum,
        fullFamily_pullback] using ((c.lowerIsoZero).blockFull n).adjoint_mul y
    mul_adjoint y := by
      simpa only [Nat.add_zero] using ((c.lowerIsoZero).blockFull n).mul_adjoint y
  }

private theorem AlignedClutching.blockFull_upper_hom
    (c : AlignedClutching p r 0) (n : ℕ) (y : Upper) :
    (c.blockFull n).upper.hom y =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (c.upper.hom y) 0 0 1) := by
  rfl

private theorem AlignedClutching.blockFull_lower_hom
    (c : AlignedClutching p r 0) (n : ℕ) (y : Lower) :
    (c.blockFull n).lower.hom y =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (c.lower.hom y) 0 0 1) := by
  rfl

/-- On the literal equator, the stabilized transition is the original
unitary transition with an identity block. -/
theorem AlignedClutching.blockFull_unitaryLoop_matrix
    (c : AlignedClutching p r 0) (n : ℕ) (u : CircleOne) :
    ((c.blockFull n).unitaryLoop u).1 =
      blockSum ((c.unitaryLoop u).1) (1 : Matrix (Fin n) (Fin n) ℂ) := by
  change (c.blockFull n).lower.hom (circleToLower u) *
    ((c.blockFull n).upper.hom (circleToUpper u))ᴴ = _
  rw [c.blockFull_lower_hom, c.blockFull_upper_hom]
  have hc : ((c.unitaryLoop u).1 : Matrix (Fin r) (Fin r) ℂ) =
      c.lower.hom (circleToLower u) *
        (c.upper.hom (circleToUpper u))ᴴ := rfl
  rw [hc]
  exact ProjectionIso.blockFullMatrix_mul_conjTranspose
    (c.lower.hom (circleToLower u)) (c.upper.hom (circleToUpper u))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
