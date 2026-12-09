module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.RestrictionKernel
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of genuine reduced projection-cycle K₀ at the cone term

For a compact attaching source and compact target, every reduced virtual
cone class whose base restriction vanishes comes from the actual suspension
collapse map. The forward direction uses a finite projection representative,
stable projection rotation, the cone-base HEP, and quotient descent. The
reverse direction is the checked zero composite.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Genuine reduced projection-cycle K₀ exactness at the cone term of a
mapping cone of a map between compact spaces. -/
theorem reducedCollapse_exact_at_cone
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (x : X) (a : ReducedKZeroSpace (Space f) (apex f)) :
    reducedRestriction f x a = 0 ↔
      ∃ b : ReducedKZeroSpace (Suspension X) (Suspension.mk 1 x),
        reducedCollapse f x b = a := by
  constructor
  · intro ha
    obtain ⟨n, p, hp⟩ := reducedPart_projection_surjective (apex f) a
    have hzero : reducedRestriction f x
        (KZeroSpace.reducedPart (apex f) p.toKZero) = 0 := by
      rw [hp]
      exact ha
    obtain ⟨v, hv⟩ :=
      reducedPart_projection_in_collapse_image_of_restriction_zero f x p hzero
    refine ⟨KZeroSpace.reducedPart (Suspension.mk 1 x) v, ?_⟩
    rw [reducedCollapse_reducedPart, hv, hp]
  · rintro ⟨b, rfl⟩
    have h := DFunLike.congr_fun (reducedRestriction_comp_reducedCollapse f x) b
    change reducedRestriction f x (reducedCollapse f x b) = 0 at h
    exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
