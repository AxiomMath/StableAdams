/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of global classes and morphisms of coefficients

`pullTop_comp_mk₀`: for `g : Y' ⟶ Y` and a morphism of sheaves `φ : G ⟶ G'` on `Y`, pullback of a
global class along `g` commutes with composition by `φ`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian
 StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- Pullback of a global class commutes with composition by a morphism of sheaves. -/
lemma pullTop_comp_mk₀ {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G G' : OSh Y} (φ : G ⟶ G') {n : ℕ}
    (x : Ext.{0} (topFree Y) G n) :
    pullTop g (x.comp (Ext.mk₀ φ) (add_zero n)) = (pullTop g x).comp (Ext.mk₀ ((oPull g).map φ)) (add_zero n) := by
  rw [pullTop, pullTop, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

variable {X Y' : TopCat.{0}}

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
