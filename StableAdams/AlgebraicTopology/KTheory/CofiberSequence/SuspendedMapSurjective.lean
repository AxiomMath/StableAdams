module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ExactAtSuspension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ExactAtCone
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Surjective suspended restriction and injective cone-base restriction

The genuine Puppe boundary pulls back exactly along the suspended attaching
map. If that pullback is surjective, exactness makes cone collapse zero, and
cone-term exactness makes the cone-base restriction injective.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The underlying genuine Puppe boundary is ordinary K₀ pullback along
the suspension of the attaching map. -/
theorem reducedPuppeBoundary_val (f : C(X, Y))
    [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (a : ReducedKZeroSpace (Suspension Y) (Puppe.targetPole f)) :
    (reducedPuppeBoundary f a).1 = KZeroSpace.map (Suspension.map f) a.1 := by
  letI : CompactSpace (Space f) := compactSpace f
  change KZeroSpace.map (base (collapse f))
      (KZeroSpace.map (Puppe.toSuspension f) a.1) = _
  calc
    _ = KZeroSpace.map ((Puppe.toSuspension f).comp (base (collapse f))) a.1 :=
      (DFunLike.congr_fun (KZeroSpace.map_comp
        (base (collapse f)) (Puppe.toSuspension f)) a.1).symm
    _ = KZeroSpace.map (Suspension.map f) a.1 := by
      congr 1

/-- Surjectivity of full suspended projection-cycle K₀ restriction makes the
actual pointed reduced Puppe boundary surjective. -/
theorem reducedPuppeBoundary_surjective_of_suspended_map_surjective
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (h : Function.Surjective (KZeroSpace.map (Suspension.map f))) :
    Function.Surjective (reducedPuppeBoundary f) := by
  intro b
  obtain ⟨a, ha⟩ := h b.1
  have hpole : Suspension.map f ((collapse f) (apex f)) =
      Puppe.targetPole f := by
    rw [collapse_apex f (Classical.choice ‹Nonempty X›)]
    rfl
  have hred : KZeroSpace.pointEval (Puppe.targetPole f) a = 0 := by
    rw [← hpole, ← KZeroSpace.pointEval_map, ha]
    exact b.2
  let a' : ReducedKZeroSpace (Suspension Y) (Puppe.targetPole f) := ⟨a, hred⟩
  refine ⟨a', ?_⟩
  apply Subtype.ext
  rw [reducedPuppeBoundary_val]
  exact ha

/-- The following collapse pullback vanishes on every reduced suspension
class when the preceding Puppe boundary is surjective. -/
theorem reducedCollapse_zero_of_suspended_map_surjective
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (h : Function.Surjective (KZeroSpace.map (Suspension.map f)))
    (x : X) (b : ReducedKZeroSpace (Suspension X) (Suspension.mk 1 x)) :
    reducedCollapse f x b = 0 := by
  let b' : ReducedKZeroSpace (Suspension X) ((collapse f) (apex f)) :=
    ⟨b.1, by rw [collapse_apex f x]; exact b.2⟩
  obtain ⟨a, ha⟩ :=
    reducedPuppeBoundary_surjective_of_suspended_map_surjective f h b'
  have hzero : reducedAttach (collapse f) (apex f) b' = 0 :=
    (reducedPuppeBoundary_exact_at_suspension f b').mpr ⟨a, ha⟩
  apply Subtype.ext
  change KZeroSpace.map (collapse f) b.1 = 0
  exact congrArg Subtype.val hzero

/-- Surjective suspended attaching restriction makes the actual cone-base
restriction injective in genuine pointed projection-cycle K₀. -/
theorem reducedRestriction_injective_of_suspended_map_surjective
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (h : Function.Surjective (KZeroSpace.map (Suspension.map f)))
    (x : X) : Function.Injective (reducedRestriction f x) := by
  intro a b hab
  have hzero : reducedRestriction f x (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨v, hv⟩ := (reducedCollapse_exact_at_cone f x (a - b)).mp hzero
  have hvzero := reducedCollapse_zero_of_suspended_map_surjective f h x v
  rw [hvzero] at hv
  exact sub_eq_zero.mp hv.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
