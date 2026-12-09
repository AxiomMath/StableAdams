module


import all TauCeti.AlgebraicTopology.Singular.Excision
public import StableAdams.Topology.Homotopy.MappingCone.Basic
import StableAdams.Topology.Homotopy.MappingCone.RelativeCohomology

@[expose] public section

set_option backward.privateInPublic true

/-!
# The base of a mapping cone is a closed embedded copy of its target

This direct quotient calculation identifies the preimage of the image of a
closed subset of `Y`. It does not need the mapping cone to be Hausdorff or
`Y` to be compact.
-/

noncomputable section

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def rawBaseValue (f : C(X, Y)) : Carrier X Y → Option Y
  | Sum.inl y => some y
  | Sum.inr (Sum.inl (x, t)) => if t = 0 then some (f x) else none
  | Sum.inr (Sum.inr _) => none

private theorem rawBaseValue_rel (f : C(X, Y))
    (a b : Carrier X Y) (h : Rel f a b) :
    rawBaseValue f a = rawBaseValue f b := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · simp [rawBaseValue]
  · have h10 : (1 : unitInterval) ≠ 0 := by norm_num
    simp [rawBaseValue, h10]

private def baseValue (f : C(X, Y)) : Space f → Option Y :=
  Quot.lift (rawBaseValue f) (rawBaseValue_rel f)

private theorem raw_mem_base_image_iff (f : C(X, Y)) (A : Set Y)
    (a : Carrier X Y) :
    (Quot.mk (Rel f) a : Space f) ∈ base f '' A ↔
      match a with
      | Sum.inl y => y ∈ A
      | Sum.inr (Sum.inl (x, t)) => f x ∈ A ∧ t = 0
      | Sum.inr (Sum.inr _) => False := by
  constructor
  · rintro ⟨y, hy, heq⟩
    have hv := congrArg (baseValue f) heq
    rcases a with y' | a'
    · change (some y : Option Y) = some y' at hv
      exact (Option.some.inj hv) ▸ hy
    · rcases a' with ⟨x, t⟩ | u
      · change (some y : Option Y) = (if t = 0 then some (f x) else none) at hv
        by_cases ht : t = 0
        · simp [ht] at hv
          exact ⟨hv ▸ hy, ht⟩
        · simp [ht] at hv
      · change (some y : Option Y) = none at hv
        cases hv
  · rcases a with y | a'
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rcases a' with ⟨x, t⟩ | u
      · rintro ⟨hx, ht⟩
        subst t
        exact ⟨f x, hx, base_eq_cylinder_zero f x⟩
      · intro h
        exact False.elim h

/-- The base inclusion takes closed subsets of `Y` to closed subsets of the
mapping cone, without a Hausdorff assumption on the mapping cone. -/
theorem base_isClosedMap (f : C(X, Y)) : IsClosedMap (base f) := by
  intro A hA
  have hpre : IsClosed
      ((Quot.mk (Rel f) : Carrier X Y → Space f) ⁻¹' (base f '' A)) := by
    apply isClosed_sum_iff.mpr
    constructor
    · have heq :
          (Sum.inl : Y → Carrier X Y) ⁻¹'
            ((Quot.mk (Rel f) : Carrier X Y → Space f) ⁻¹' (base f '' A)) = A := by
        ext y
        exact raw_mem_base_image_iff f A (Sum.inl y)
      exact heq.symm ▸ hA
    · apply isClosed_sum_iff.mpr
      constructor
      · have heq :
            (Sum.inl : X × unitInterval → (X × unitInterval) ⊕ PUnit.{1}) ⁻¹'
              ((Sum.inr : ((X × unitInterval) ⊕ PUnit.{1}) → Carrier X Y) ⁻¹'
                ((Quot.mk (Rel f) : Carrier X Y → Space f) ⁻¹' (base f '' A))) =
              {p : X × unitInterval | f p.1 ∈ A ∧ p.2 = 0} := by
          ext p
          exact raw_mem_base_image_iff f A (Sum.inr (Sum.inl p))
        have hA' : IsClosed {p : X × unitInterval | f p.1 ∈ A} :=
          hA.preimage (f.continuous.comp continuous_fst)
        have h0 : IsClosed {p : X × unitInterval | p.2 = 0} :=
          isClosed_singleton.preimage continuous_snd
        exact heq.symm ▸ (hA'.inter h0)
      · have heq :
            (Sum.inr : PUnit.{1} → (X × unitInterval) ⊕ PUnit.{1}) ⁻¹'
              ((Sum.inr : ((X × unitInterval) ⊕ PUnit.{1}) → Carrier X Y) ⁻¹'
                ((Quot.mk (Rel f) : Carrier X Y → Space f) ⁻¹' (base f '' A))) = ∅ := by
          ext u
          cases u
          exact raw_mem_base_image_iff f A (Sum.inr (Sum.inr PUnit.unit))
        exact heq.symm ▸ isClosed_empty
  have hquot : Topology.IsQuotientMap (fun a : Carrier X Y => (Quot.mk (Rel f) a : Space f)) :=
    isQuotientMap_quot_mk
  exact (hquot.isClosed_preimage (s := base f '' A)).mp hpre

/-- The mapping-cone base is always a closed embedding, for an arbitrary
continuous attaching map. -/
theorem base_isClosedEmbedding (f : C(X, Y)) : Topology.IsClosedEmbedding (base f) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (base f).continuous (Relative.base_injective f) (base_isClosedMap f)

/-- The original target is homeomorphic to its subspace image in the cone,
without compactness or Hausdorff assumptions. -/
def baseHomeomorphImage (f : C(X, Y)) :
    Y ≃ₜ Set.range (base f) :=
  (base_isClosedEmbedding f).isEmbedding.toHomeomorph

end StableAdams.SphereKTheory.TopologicalMappingCone
