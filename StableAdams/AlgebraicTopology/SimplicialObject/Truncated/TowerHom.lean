module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps of simplicial objects from coherent towers of truncated maps

A family of maps `φ n : K|_{≤ n} ⟶ W|_{≤ n}` of truncations, each restricting to the previous
one, comes from a unique map `K ⟶ W` (`towerHom`), whose `n`-truncation is `φ n`.
-/

universe v u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] {K W : SimplicialObject C}
  (φ : ∀ n : ℕ, (SimplicialObject.truncation n).obj K ⟶ (SimplicialObject.truncation n).obj W)
  (hφ : ∀ n : ℕ, (SimplicialObject.Truncated.trunc C (n + 1) n (by omega)).map (φ (n + 1)) = φ n)

include hφ in
lemma towerHom_app_eq (a : SimplexCategory) {N : ℕ} (h : a.len ≤ N) :
    (φ N).app (op ⟨a, h⟩) = (φ a.len).app (op ⟨a, le_rfl⟩) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, ← hφ m]
    rfl

include hφ in
/-- The map of simplicial objects assembled from a coherent tower of truncated maps. -/
def towerHom : K ⟶ W where
  app a := (φ a.unop.len).app (op ⟨a.unop, le_rfl⟩)
  naturality a b g := by
    have := (φ (max a.unop.len b.unop.len)).naturality (Quiver.Hom.op (ObjectProperty.homMk
      (X := (⟨b.unop, le_max_right _ _⟩ : SimplexCategory.Truncated (max a.unop.len b.unop.len)))
      (Y := ⟨a.unop, le_max_left _ _⟩) g.unop))
    rw [towerHom_app_eq φ hφ b.unop, towerHom_app_eq φ hφ a.unop] at this
    exact this

lemma truncation_map_towerHom (n : ℕ) :
    (SimplicialObject.truncation n).map (towerHom φ hφ) = φ n := by
  ext ⟨⟨a, ha⟩⟩
  exact (towerHom_app_eq φ hφ a ha).symm

lemma towerHom_app (a : SimplexCategoryᵒᵖ) :
    (towerHom φ hφ).app a = (φ a.unop.len).app (op ⟨a.unop, le_rfl⟩) := rfl

end StableAdams.EtaleHomotopyType
