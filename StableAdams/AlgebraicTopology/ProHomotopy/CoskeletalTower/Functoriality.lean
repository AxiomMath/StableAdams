module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the ♮-tower maps

The coskeletal ♮-tower construction `Pro.natMap` (`Pro(SSet) → Pro(Ho)`) is strictly functorial on
pro-morphisms:

* `natMap_pre`: precomposition with the tower map on a level-`n` germ is the level-`n` germ of the
  precomposition;
* **`natMap_id`**, **`natMap_comp`**;
* `natMapIso`: isomorphisms of pro-objects give isomorphisms of towers.

A ♮-tower isomorphism is not an unrestricted pro-isomorphism of the underlying pro-objects.
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Opposite

namespace StableAdams.EtaleHomotopyType

namespace Pro

open CoskTest

section unpointed

variable {P Q R : Obj.{w₁, w₂} SSet.{u}}

lemma natMap_pre (φ : P ⟶ Q) {n : ℕ} {c : SSet.{u}} (g : Germ Q c) :
    Hom.pre (natMap φ) (natGermOf (n := n) g) = natGermOf (n := n) (Hom.pre φ g) := by
  obtain ⟨j, a, rfl⟩ := Germ.mk_surjective g
  rw [natGermOf_mk, Hom.pre_mk, Hom.pre_mk]
  exact natGermOf_post _ a rfl _

/-- **The ♮-tower of the identity.** -/
theorem natMap_id (P : Obj.{w₁, w₂} SSet.{u}) : natMap (𝟙 P) = 𝟙 (natObj P) := by
  refine Hom.ext (funext fun y => ?_)
  change natGermOf (n := y.2.unop) (Germ.mk (X := P) y.1 (𝟙 _)) = Germ.mk (X := natObj P) y (𝟙 _)
  rw [natGermOf_mk, CategoryTheory.Functor.map_id]

/-- **The ♮-tower of a composite.** -/
theorem natMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) : natMap (φ ≫ ψ) = natMap φ ≫ natMap ψ := by
  refine Hom.ext (funext fun y => ?_)
  change natGermOf (n := y.2.unop) (Hom.pre φ (Hom.app ψ y.1)) =
    Hom.pre (natMap φ) (natGermOf (n := y.2.unop) (Hom.app ψ y.1))
  rw [natMap_pre]

/-- The ♮-tower of an isomorphism of pro-objects. -/
def natMapIso (e : P ≅ Q) : natObj P ≅ natObj Q where
  hom := natMap e.hom
  inv := natMap e.inv
  hom_inv_id := by rw [← natMap_comp, e.hom_inv_id, natMap_id]
  inv_hom_id := by rw [← natMap_comp, e.inv_hom_id, natMap_id]

end unpointed

end Pro

end StableAdams.EtaleHomotopyType
