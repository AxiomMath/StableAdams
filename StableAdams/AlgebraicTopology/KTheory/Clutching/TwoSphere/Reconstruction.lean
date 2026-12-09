module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Recovering arbitrary reduced S² K₀ projection classes from loop projectors

An aligned hemisphere clutching frame on an arbitrary finite sphere projection
can absorb its full stabilizer into the projection. The resulting class agrees
with the explicit loop rotation projector by the checked homotopy recovery
theorem. Removing the constant full class yields equality in pointed reduced
K₀.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private theorem upperRestriction_blockFull {m k : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) :
    upperRestriction (p.blockDirectSum (fullFamily SphereTwo k)) =
      (upperRestriction p).blockDirectSum (fullFamily Upper k) := by
  simp only [upperRestriction, ProjectionFamily.pullback_blockDirectSum,
    fullFamily_pullback]

private theorem lowerRestriction_blockFull {m k : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) :
    lowerRestriction (p.blockDirectSum (fullFamily SphereTwo k)) =
      (lowerRestriction p).blockDirectSum (fullFamily Lower k) := by
  simp only [lowerRestriction, ProjectionFamily.pullback_blockDirectSum,
    fullFamily_pullback]

/-- A stabilizer already in a clutching pair can be absorbed into its
projection family, leaving no separate stabilizer. -/
def AlignedClutching.absorbStabilizer {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    AlignedClutching (p.blockDirectSum (fullFamily SphereTwo k)) (r + k) 0 where
  upper := {
    hom := c.upper.hom
    continuous_hom := c.upper.continuous_hom
    adjoint_mul y := by
      rw [blockDirectSum_fullZero, upperRestriction_blockFull]
      exact c.upper.adjoint_mul y
    mul_adjoint y := by
      exact c.upper.mul_adjoint y
  }
  lower := {
    hom := c.lower.hom
    continuous_hom := c.lower.continuous_hom
    adjoint_mul y := by
      rw [blockDirectSum_fullZero, lowerRestriction_blockFull]
      exact c.lower.adjoint_mul y
    mul_adjoint y := by
      exact c.lower.mul_adjoint y
  }

/-- Absorbing a full stabilizer does not change the actual unitary loop. -/
theorem AlignedClutching.absorbStabilizer_unitaryLoop {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    c.absorbStabilizer.unitaryLoop = c.unitaryLoop := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rfl

/-- The explicit loop projector recovers the stabilized K₀ class of an
arbitrary finite S² projection family from its actual transition loop. -/
theorem AlignedClutching.toKZero_eq_loopSphereProjection {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    (p.blockDirectSum (fullFamily SphereTwo k)).toKZero =
      (loopSphereProjection (unitaryAdjointLoop c.unitaryLoop)).toKZero := by
  let d := loopSphereAlignedClutching (unitaryAdjointLoop c.unitaryLoop)
  have hloop : c.absorbStabilizer.unitaryLoop = d.unitaryLoop := by
    rw [c.absorbStabilizer_unitaryLoop,
      loopSphereAlignedClutching_realizes_unitaryLoop]
  have hhom : c.absorbStabilizer.unitaryLoop.Homotopic d.unitaryLoop := by
    rw [hloop]
  exact toKZero_eq_of_homotopic_alignedClutching
    (p.blockDirectSum (fullFamily SphereTwo k))
    (loopSphereProjection (unitaryAdjointLoop c.unitaryLoop))
    c.absorbStabilizer d hhom

private theorem reducedPart_fullFamily_zero (k : ℕ) (z : SphereTwo) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z
      (fullFamily SphereTwo k).toKZero = 0 := by
  apply Subtype.ext
  change (fullFamily SphereTwo k).toKZero -
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.constant SphereTwo
        (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.pointEval z
          (fullFamily SphereTwo k).toKZero) = 0
  exact sub_eq_zero.mpr (fullFamily_toKZero_eq_constant k z)

/-- Pointed K₀ recovery removes the full stabilizer, so every finite
projection's reduced class is realized by its loop projector. -/
theorem AlignedClutching.reducedPart_eq_loopSphereProjection {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) (z : SphereTwo) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z p.toKZero =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z
        (loopSphereProjection (unitaryAdjointLoop c.unitaryLoop)).toKZero := by
  have h := congrArg
    (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z)
      c.toKZero_eq_loopSphereProjection
  rw [ProjectionFamily.toKZero_blockDirectSum, map_add,
    reducedPart_fullFamily_zero, add_zero] at h
  exact h

/-- Every finite projection's reduced class is represented by a rotation
projection built from one actual finite unitary loop. -/
theorem exists_loopSphereProjection_reducedPart_eq {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (z₀ : Equator) (z : SphereTwo) :
    ∃ N : ℕ, ∃ U : C(CircleOne, UnitaryMatrices N),
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z p.toKZero =
        StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace.reducedPart z
          (loopSphereProjection (unitaryAdjointLoop U)).toKZero := by
  obtain ⟨c⟩ := stableClutching_nonempty p z₀
  let d := c.toAlignedClutching
  exact ⟨(p z₀.1).rank + c.stabilizer, d.unitaryLoop,
    d.reducedPart_eq_loopSphereProjection z⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
