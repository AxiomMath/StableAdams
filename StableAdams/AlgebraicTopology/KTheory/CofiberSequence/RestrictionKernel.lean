module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.CollapseImageOfHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.PullbackSplitting
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.StablyTrivialExtension
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableHomotopyOfKZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A projection class in the cone restriction kernel comes from collapse

A reduced cone projection class with zero base restriction has a base
projection class equal to a full trivial class. The checked stable rotation
and HEP descent put its reduced class in the suspension-collapse image.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reducing a suspension K₀ class at the upper pole and pulling it back
agrees with reducing its cone pullback at the apex. -/
theorem reducedCollapse_reducedPart (f : C(X, Y)) [Nonempty X]
    (x : X) (b : KZeroSpace (Suspension X)) :
    reducedCollapse f x (KZeroSpace.reducedPart (Suspension.mk 1 x) b) =
      KZeroSpace.reducedPart (apex f) (suspensionPullback f b) := by
  apply Subtype.ext
  change KZeroSpace.map (collapse f)
    (b - KZeroSpace.constant (Suspension X)
      (KZeroSpace.pointEval (Suspension.mk 1 x) b)) =
    KZeroSpace.map (collapse f) b -
      KZeroSpace.constant (Space f)
        (KZeroSpace.pointEval (apex f)
          (KZeroSpace.map (collapse f) b))
  rw [map_sub, KZeroSpace.map_constant,
    KZeroSpace.pointEval_map, collapse_apex f x]


/-- A genuine finite cone projection whose reduced base restriction
vanishes has its reduced K₀ class in the suspension-collapse image. -/
theorem reducedPart_projection_in_collapse_image_of_restriction_zero {m : ℕ}
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (x : X) (p : ProjectionFamily (Space f) (Fin m))
    (hzero : reducedRestriction f x
      (KZeroSpace.reducedPart (apex f) p.toKZero) = 0) :
    ∃ b : KZeroSpace (Suspension X),
      KZeroSpace.reducedPart (apex f) (suspensionPullback f b) =
        KZeroSpace.reducedPart (apex f) p.toKZero := by
  let q : ProjectionFamily Y (Fin m) := ProjectionFamily.pullback (base f) p
  have hred : KZeroSpace.reducedPart (f x) q.toKZero = 0 := by
    calc
      KZeroSpace.reducedPart (f x) q.toKZero =
          reducedRestriction f x
            (KZeroSpace.reducedPart (apex f) p.toKZero) := by
        rw [ProjectionFamily.toKZero_pullback]
        exact (reducedRestriction_reducedPart f x p.toKZero).symm
      _ = 0 := hzero
  let r : ℕ := (q (f x)).rank
  have hfull : q.toKZero = (fullFamily Y r).toKZero :=
    projectionFamily_toKZero_eq_full_of_reducedPart_eq_zero q (f x) hred
  obtain ⟨k, H, hHzero, hHone⟩ :=
    stableProjectionHomotopy_of_toKZero_eq q (fullFamily Y r) hfull
  let P : ProjectionFamily (Space f) (Fin ((m + k) + (r + k))) :=
    (p.blockDirectSum (fullFamily (Space f) k)).leftPad (r + k)
  have hPbase : ProjectionFamily.pullback (base f) P =
      (q.blockDirectSum (fullFamily Y k)).leftPad (r + k) := by
    apply ProjectionFamily.ext
    intro y
    simp only [P, q, ProjectionFamily.pullback_apply,
      ProjectionFamily.leftPad_apply, ProjectionFamily.blockDirectSum_apply,
      fullFamily_apply]
  have hstart : H.timeSlice 0 = ProjectionFamily.pullback (base f) P :=
    hHzero.trans hPbase.symm
  have hconst : ∀ y y' : Y, H (y, 1) = H (y', 1) := by
    intro y y'
    have hy := congrArg
      (fun A : ProjectionFamily Y (Fin ((m + k) + (r + k))) => A y) hHone
    have hy' := congrArg
      (fun A : ProjectionFamily Y (Fin ((m + k) + (r + k))) => A y') hHone
    change H (y, 1) =
      (ProjectionFamily.rightPad (m + k)
        ((fullFamily Y r).blockDirectSum (fullFamily Y k))) y at hy
    change H (y', 1) =
      (ProjectionFamily.rightPad (m + k)
        ((fullFamily Y r).blockDirectSum (fullFamily Y k))) y' at hy'
    calc
      H (y, 1) =
          (ProjectionFamily.rightPad (m + k)
            ((fullFamily Y r).blockDirectSum (fullFamily Y k))) y := hy
      _ = (ProjectionFamily.rightPad (m + k)
            ((fullFamily Y r).blockDirectSum (fullFamily Y k))) y' := by
        simp only [ProjectionFamily.rightPad_apply,
          ProjectionFamily.blockDirectSum_apply, fullFamily_apply]
      _ = H (y', 1) := hy'.symm
  obtain ⟨Q, hQ⟩ :=
    projection_toKZero_in_collapse_image_of_baseHomotopy f P H hstart hconst
  have hPred : KZeroSpace.reducedPart (apex f) P.toKZero =
      KZeroSpace.reducedPart (apex f) p.toKZero := by
    calc
      KZeroSpace.reducedPart (apex f) P.toKZero =
          KZeroSpace.reducedPart (apex f)
            (p.toKZero + (fullFamily (Space f) k).toKZero) := by
        rw [ProjectionFamily.toKZero_leftPad,
          ProjectionFamily.toKZero_blockDirectSum]
      _ = KZeroSpace.reducedPart (apex f) p.toKZero := by
        rw [map_add, reducedPart_fullFamily_eq_zero, add_zero]
  refine ⟨Q.toKZero, ?_⟩
  change KZeroSpace.reducedPart (apex f)
    (KZeroSpace.map (collapse f) Q.toKZero) =
      KZeroSpace.reducedPart (apex f) p.toKZero
  rw [← hQ]
  exact hPred

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
