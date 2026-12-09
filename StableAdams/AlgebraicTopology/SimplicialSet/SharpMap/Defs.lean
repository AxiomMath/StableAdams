module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp maps of simplicial sets

A simplicial map `p : X ⟶ B` is *sharp* if for every
weak equivalence `u : A ⟶ A'` over `B` (with arbitrary structure maps `a : A ⟶ B`,
`a' : A' ⟶ B`, `u ≫ a' = a`) the actual map of strict pullbacks `X ×_B A ⟶ X ×_B A'` is a weak
equivalence. Weak equivalences are those of the selected Kan–Quillen model structure
(`KanQuillen.modelCategory`). No fibrancy, connectedness or nonemptiness is required.
-/

open CategoryTheory Limits HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel

attribute [local instance] KanQuillen.modelCategory

/-- The actual map of strict pullbacks `X ×_B A ⟶ X ×_B A'` induced by a map `u` over `B`. -/
noncomputable def sharpMap {X B A A' : SSet.{u}} (p : X ⟶ B) (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A')
    (hu : u ≫ a' = a) : pullback p a ⟶ pullback p a' :=
  pullback.map p a p a' (𝟙 X) u (𝟙 B) (by simp) (by simp [hu])

@[reassoc (attr := simp)]
lemma sharpMap_fst {X B A A' : SSet.{u}} (p : X ⟶ B) (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A')
    (hu : u ≫ a' = a) : sharpMap p a a' u hu ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [sharpMap, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)]
lemma sharpMap_snd {X B A A' : SSet.{u}} (p : X ⟶ B) (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A')
    (hu : u ≫ a' = a) : sharpMap p a a' u hu ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u := by
  rw [sharpMap, pullback.lift_snd]

/-- **Sharp maps.** `p : X ⟶ B` is sharp if base change along `p`
carries every weak equivalence over `B` to a weak equivalence. -/
def IsSharp {X B : SSet.{u}} (p : X ⟶ B) : Prop :=
  ∀ ⦃A A' : SSet.{u}⦄ (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A') (hu : u ≫ a' = a),
    weakEquivalences SSet.{u} u → weakEquivalences SSet.{u} (sharpMap p a a' u hu)

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
