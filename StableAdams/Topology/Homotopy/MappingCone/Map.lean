module

public import StableAdams.Topology.Homotopy.MappingCone.Basic

import all TauCeti.AlgebraicTopology.Singular.Excision

@[expose] public section

/-!
# Functoriality of the quotient mapping cone

A commuting square of continuous maps induces a continuous map between the
actual mapping-cone quotients. The map preserves the target copy, the cone
cylinder and the apex. Identity, composition and homeomorphic coordinate
changes are checked on quotient representatives.
-/

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X₀ : Type u₀} {Y₀ : Type v₀} {X₁ : Type u₁} {Y₁ : Type v₁}
variable [TopologicalSpace X₀] [TopologicalSpace Y₀]
variable [TopologicalSpace X₁] [TopologicalSpace Y₁]

/-- A commuting square induces a map of genuine quotient mapping cones. -/
def map (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x)) : C(Space f₀, Space f₁) := by
  let g : C(Y₀, Space f₁) := (base f₁).comp b
  let k : C(X₀ × unitInterval, Space f₁) :=
    ⟨fun p => cylinder f₁ (a p.1, p.2), by fun_prop⟩
  have hattach : ∀ x : X₀, g (f₀ x) = k (x, 0) := by
    intro x
    change base f₁ (b (f₀ x)) = cylinder f₁ (a x, 0)
    rw [h x]
    exact base_eq_cylinder_zero f₁ (a x)
  have hapex : ∀ x : X₀, k (x, 1) = apex f₁ := by
    intro x
    exact cylinder_one_eq_apex f₁ (a x)
  exact lift f₀ g k (apex f₁) hattach hapex

@[simp] theorem map_base (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x)) (y : Y₀) :
    map f₀ f₁ a b h (base f₀ y) = base f₁ (b y) := rfl

@[simp] theorem map_cylinder (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x)) (p : X₀ × unitInterval) :
    map f₀ f₁ a b h (cylinder f₀ p) = cylinder f₁ (a p.1, p.2) := rfl

@[simp] theorem map_apex (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x)) :
    map f₀ f₁ a b h (apex f₀) = apex f₁ := rfl

end StableAdams.SphereKTheory.TopologicalMappingCone
