module

public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing of higher direct images at a point

`ExtLocVanishAt f F n y` is the stalk at `y` of the vanishing of `R^{n+1} f_* F`: every class in
`H^{n+1}(f⁻¹V; F)` with `y ∈ V` dies on `f⁻¹W` for some open `y ∈ W ⊆ V`. The condition
`ExtLocVanish f F n` is its conjunction over all `y` (`extLocVanish_iff_forall_at`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **The stalk at `y` of the vanishing of `R^{n+1} f_* F`.** -/
def ExtLocVanishAt (n : ℕ) (y : Y) : Prop :=
  ∀ (V : Opens Y), y ∈ V → ∀ c : Ext.{u} (freeOpen ((Opens.map f).obj V)) F (n + 1),
    ∃ (W : Opens Y) (h : W ≤ V), y ∈ W ∧ extRes ((Opens.map f).monotone h) c = 0

lemma extLocVanish_iff_forall_at (n : ℕ) : ExtLocVanish f F n ↔ ∀ y, ExtLocVanishAt f F n y :=
  ⟨fun h y V hy c => h V y hy c, fun h V y hy c => h y V hy c⟩

variable {f}

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
