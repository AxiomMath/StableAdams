module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.PuppeComparison
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ExactAtBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness at the suspension term of the reduced Puppe K₀ sequence

The pointed Puppe comparison identifies reduced K₀ of the iterated cone
with reduced K₀ of the suspension of the original target. Composing its
inverse with genuine reduced restriction for the collapse map gives the
boundary. Exactness follows by applying the checked base-term theorem to
that collapse map.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The genuine pointed reduced projection-cycle K₀ Puppe boundary, induced
by inverse Puppe comparison and restriction of the iterated cone to the
suspension of the attaching source. -/
def reducedPuppeBoundary (f : C(X, Y))
    [CompactSpace X] [CompactSpace Y] [Nonempty X] :
    ReducedKZeroSpace (Suspension Y) (Puppe.targetPole f) →+
      ReducedKZeroSpace (Suspension X) ((collapse f) (apex f)) := by
  letI : CompactSpace (Space f) := compactSpace f
  exact (reducedRestriction (collapse f) (apex f)).comp
    (Puppe.reducedKZeroEquiv f).symm.toAddMonoidHom

/-- A reduced suspension-source class is in the image of the genuine Puppe
boundary exactly when its pullback along the collapse map vanishes. -/
theorem reducedPuppeBoundary_exact_at_suspension (f : C(X, Y))
    [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (b : ReducedKZeroSpace (Suspension X) ((collapse f) (apex f))) :
    reducedAttach (collapse f) (apex f) b = 0 ↔
      ∃ a : ReducedKZeroSpace (Suspension Y) (Puppe.targetPole f),
        reducedPuppeBoundary f a = b := by
  letI : CompactSpace (Space f) := compactSpace f
  rw [reducedRestriction_exact_at_base (collapse f) (apex f) b]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Puppe.reducedKZeroEquiv f c, ?_⟩
    change reducedRestriction (collapse f) (apex f)
      ((Puppe.reducedKZeroEquiv f).symm (Puppe.reducedKZeroEquiv f c)) = b
    simpa using hc
  · rintro ⟨a, ha⟩
    refine ⟨(Puppe.reducedKZeroEquiv f).symm a, ?_⟩
    change reducedRestriction (collapse f) (apex f)
      ((Puppe.reducedKZeroEquiv f).symm a) = b at ha
    exact ha

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
