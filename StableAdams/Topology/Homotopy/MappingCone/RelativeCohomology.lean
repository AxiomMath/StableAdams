module

import all TauCeti.AlgebraicTopology.Cohomology.Relative
import all TauCeti.Topology.Category.TopPair

import all TauCeti.AlgebraicTopology.Singular.Excision
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Category.TopPair
public import StableAdams.Topology.Homotopy.MappingCone.Basic

@[expose] public section

set_option backward.privateInPublic true

/-!
# Integral relative cohomology of a mapping cone

The base of the mapping cone is treated as its image subspace.  The collapse
to the suspension is a genuine map of pairs, and hence acts on relative
singular cochains and cohomology.  TauCeti's long exact sequence of a pair
specializes to this cone pair.  An isomorphism between relative cohomology
and the cohomology of the base quotient needs a separate comparison theorem.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.TopologicalMappingCone.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The mapping cone paired with the image of its base inclusion. -/
def conePair (f : C(X, Y)) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (TopologicalMappingCone.Space f))
    (Set.range (TopologicalMappingCone.base f))

/-- A set-level label of the mapping-cone base.  It is used only to
prove injectivity and is not asserted to be continuous. -/
private def baseLabel (f : C(X, Y)) : TopologicalMappingCone.Space f → Option Y := by
  classical
  let raw : TopologicalMappingCone.Carrier X Y → Option Y := fun a =>
    match a with
    | Sum.inl y => some y
    | Sum.inr (Sum.inl (x, t)) => if t = 0 then some (f x) else none
    | Sum.inr (Sum.inr _) => none
  have hrel : ∀ a b : TopologicalMappingCone.Carrier X Y,
      TopologicalMappingCone.Rel f a b → raw a = raw b := by
    intro a b hab
    rcases hab with ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩
    · rw [ha, hb]
      simp [raw]
    · rw [ha, hb]
      have h10 : (1 : unitInterval) ≠ 0 := by norm_num
      simp [raw, h10]
  exact Quot.lift raw hrel

/-- Distinct points of `Y` remain distinct in the mapping cone.  This
asserts injectivity only; identifying the image subspace with the original
topology of `Y` requires an embedding theorem. -/
theorem base_injective (f : C(X, Y)) : Function.Injective (TopologicalMappingCone.base f) := by
  intro y y' h
  have hh := congrArg (baseLabel f) h
  change (some y : Option Y) = some y' at hh
  exact Option.some.inj hh

/-- The standard integral coefficient object. -/
abbrev intCoeff : ModuleCat ℤ := ModuleCat.of ℤ ℤ

end StableAdams.SphereKTheory.TopologicalMappingCone.Relative
