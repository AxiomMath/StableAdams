module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.AttachingKernel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the genuine reduced projection-cycle K₀ cofiber sequence at the base

Every reduced virtual class is the reduced class of one finite projection
family. If its attaching pullback vanishes, the checked stable rotation gives
a projection homotopy to a full trivial family, which glues over the cone.
The converse is the checked cone-cylinder homotopy.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Genuine projection-cycle reduced K₀ exactness at the target of an
arbitrary mapping cone with compact attaching source. -/
theorem reducedRestriction_exact_at_base
    (f : C(X, Y)) [CompactSpace X] (x : X)
    (b : ReducedKZeroSpace Y (f x)) :
    reducedAttach f x b = 0 ↔
      ∃ a : ReducedKZeroSpace (Space f) (apex f),
        reducedRestriction f x a = b := by
  constructor
  · intro hb
    obtain ⟨n, p, hp⟩ := reducedPart_projection_surjective (f x) b
    have hzero : reducedAttach f x
        (KZeroSpace.reducedPart (f x) p.toKZero) = 0 := by
      rw [hp]
      exact hb
    obtain ⟨a, ha⟩ :=
      reducedRestriction_has_preimage_of_reducedAttach_projection_zero
        f x p hzero
    exact ⟨a, ha.trans hp⟩
  · rintro ⟨a, rfl⟩
    have h := DFunLike.congr_fun (reducedAttach_comp_reducedRestriction f x) a
    change reducedAttach f x (reducedRestriction f x a) = 0 at h
    exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
