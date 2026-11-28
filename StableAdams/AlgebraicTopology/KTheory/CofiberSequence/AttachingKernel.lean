module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.PullbackSplitting
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.StablyTrivialExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A reduced attaching kernel class represented by one projection extends

The zero reduced attaching condition says that the genuine projection-cycle
K₀ class of the attaching pullback is constant. Scalar K₀ classification
identifies that constant with a full finite projection, and the stable
rotation constructs a cone extension.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The reduced attaching class of a finite base projection vanishes only if
its attaching pullback is a full trivial class of the same pointwise rank. -/
theorem attaching_toKZero_eq_full_of_reducedAttach_zero {m : ℕ}
    (f : C(X, Y)) (x : X) (p : ProjectionFamily Y (Fin m))
    (hzero : reducedAttach f x
      (KZeroSpace.reducedPart (f x) p.toKZero) = 0) :
    (ProjectionFamily.pullback f p).toKZero =
      (fullFamily X (p (f x)).rank).toKZero := by
  have hred : KZeroSpace.reducedPart x
      (ProjectionFamily.pullback f p).toKZero = 0 := by
    rw [ProjectionFamily.toKZero_pullback]
    calc
      KZeroSpace.reducedPart x (KZeroSpace.map f p.toKZero) =
          ReducedKZeroSpace.map f x
            (KZeroSpace.reducedPart (f x) p.toKZero) :=
        (KZeroSpace.reducedPart_map f x p.toKZero).symm
      _ = 0 := hzero
  simpa only [ProjectionFamily.pullback_apply] using
    projectionFamily_toKZero_eq_full_of_reducedPart_eq_zero
      (ProjectionFamily.pullback f p) x hred

/-- A base reduced class represented by one finite projection lies in the
image of reduced cone restriction whenever its reduced attaching pullback
vanishes. This is an exactness result for projection representatives. -/
theorem reducedRestriction_has_preimage_of_reducedAttach_projection_zero {m : ℕ}
    (f : C(X, Y)) [CompactSpace X] (x : X)
    (p : ProjectionFamily Y (Fin m))
    (hzero : reducedAttach f x
      (KZeroSpace.reducedPart (f x) p.toKZero) = 0) :
    ∃ a : ReducedKZeroSpace (Space f) (apex f),
      reducedRestriction f x a = KZeroSpace.reducedPart (f x) p.toKZero := by
  letI : Nonempty X := ⟨x⟩
  have hfull := attaching_toKZero_eq_full_of_reducedAttach_zero f x p hzero
  exact reducedRestriction_has_preimage_of_projection_attach_full
    f x p (p (f x)).rank hfull

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
