module

public import Mathlib.Topology.UnitInterval

import all TauCeti.AlgebraicTopology.Singular.Excision
public import Aesop.BuiltinRules

@[expose] public section

/-!
# Topological mapping cones

For a continuous map `f : X → Y`, this is the quotient of the disjoint union
`Y ⊕ (X × I) ⊕ {apex}` by the two endpoint identifications.  The extra apex
remains present even when `X` is empty.  It is a genuine quotient topological
space; no cohomology or cell-attachment calculation is asserted here.
-/

noncomputable section

universe u v w

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The target, cylinder and apex before endpoint identifications. -/
def Carrier (X : Type u) (Y : Type v) : Type (max u v) :=
  Y ⊕ ((X × unitInterval) ⊕ PUnit.{1})

instance : TopologicalSpace (Carrier X Y) :=
  inferInstanceAs (TopologicalSpace (Y ⊕ ((X × unitInterval) ⊕ PUnit.{1})))

instance [CompactSpace X] [CompactSpace Y] : CompactSpace (Carrier X Y) :=
  inferInstanceAs (CompactSpace (Y ⊕ ((X × unitInterval) ⊕ PUnit.{1})))

/-- Endpoint identifications generating the mapping-cone quotient. -/
def Rel (f : C(X, Y)) (a b : Carrier X Y) : Prop :=
  (∃ x : X,
    a = Sum.inl (f x) ∧
    b = Sum.inr (Sum.inl (x, 0))) ∨
  (∃ x : X,
    a = Sum.inr (Sum.inl (x, 1)) ∧
    b = Sum.inr (Sum.inr PUnit.unit))

/-- The topological mapping cone with an explicit apex. -/
def Space (f : C(X, Y)) : Type (max u v) := Quot (Rel f)

instance (f : C(X, Y)) : TopologicalSpace (Space f) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel f)))

/-- Include the target in the mapping cone. -/
def base (f : C(X, Y)) : C(Y, Space f) :=
  ⟨fun y => Quot.mk (Rel f) (Sum.inl y),
    continuous_quot_mk.comp continuous_inl⟩

/-- Include the cylinder in the mapping cone. -/
def cylinder (f : C(X, Y)) : C(X × unitInterval, Space f) :=
  ⟨fun p => Quot.mk (Rel f) (Sum.inr (Sum.inl p)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- The cone point, present also for an empty domain. -/
def apex (f : C(X, Y)) : Space f :=
  Quot.mk (Rel f) (Sum.inr (Sum.inr PUnit.unit))

@[simp] theorem base_eq_cylinder_zero (f : C(X, Y)) (x : X) :
    base f (f x) = cylinder f (x, 0) :=
  Quot.sound (Or.inl ⟨x, rfl, rfl⟩)

@[simp] theorem cylinder_one_eq_apex (f : C(X, Y)) (x : X) :
    cylinder f (x, 1) = apex f :=
  Quot.sound (Or.inr ⟨x, rfl, rfl⟩)

/-- A map on the target and a map on the cylinder, agreeing at both ends,
induces a continuous map out of the mapping cone. -/
def lift {Z : Type w} [TopologicalSpace Z] (f : C(X, Y))
    (g : C(Y, Z)) (h : C(X × unitInterval, Z)) (z : Z)
    (hattach : ∀ x : X, g (f x) = h (x, 0))
    (hapex : ∀ x : X, h (x, 1) = z) : C(Space f, Z) := by
  let raw : Carrier X Y → Z := Sum.elim g (Sum.elim h (fun _ => z))
  have hrel : ∀ a b : Carrier X Y, Rel f a b → raw a = raw b := by
    intro a b hab
    rcases hab with ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩
    · rw [ha, hb]
      exact hattach x
    · rw [ha, hb]
      exact hapex x
  have hraw : Continuous raw :=
    g.continuous.sumElim (h.continuous.sumElim continuous_const)
  exact ⟨Quot.lift raw hrel, continuous_quot_lift hrel hraw⟩

@[simp] theorem lift_base {Z : Type w} [TopologicalSpace Z] (f : C(X, Y))
    (g : C(Y, Z)) (h : C(X × unitInterval, Z)) (z : Z)
    (hattach : ∀ x : X, g (f x) = h (x, 0))
    (hapex : ∀ x : X, h (x, 1) = z) (y : Y) :
    lift f g h z hattach hapex (base f y) = g y := rfl

@[simp] theorem lift_cylinder {Z : Type w} [TopologicalSpace Z] (f : C(X, Y))
    (g : C(Y, Z)) (h : C(X × unitInterval, Z)) (z : Z)
    (hattach : ∀ x : X, g (f x) = h (x, 0))
    (hapex : ∀ x : X, h (x, 1) = z) (p : X × unitInterval) :
    lift f g h z hattach hapex (cylinder f p) = h p := rfl

@[simp] theorem lift_apex {Z : Type w} [TopologicalSpace Z] (f : C(X, Y))
    (g : C(Y, Z)) (h : C(X × unitInterval, Z)) (z : Z)
    (hattach : ∀ x : X, g (f x) = h (x, 0))
    (hapex : ∀ x : X, h (x, 1) = z) :
    lift f g h z hattach hapex (apex f) = z := rfl

/-- A mapping cone of a map between compact spaces is compact. -/
theorem compactSpace (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] :
    CompactSpace (Space f) := by
  change CompactSpace (Quot (Rel f))
  infer_instance

end StableAdams.SphereKTheory.TopologicalMappingCone
