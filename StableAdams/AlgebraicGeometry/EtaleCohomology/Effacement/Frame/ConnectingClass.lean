/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of global classes and connecting classes

`pullTop_comp_extClass`: for `g : Y' ⟶ Y` and a short exact sequence `S` of sheaves on `Y`, pullback
of global classes along `g` commutes with composition by the connecting class of `S`. On the
pulled-back side the connecting class is that of the pulled-back sequence `g^* S`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian
 StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Pullback of global classes commutes with connecting classes.** -/
theorem pullTop_comp_extClass {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {S : ShortComplex (OSh Y)} (hS : S.ShortExact)
    {n : ℕ} (x : Ext.{0} (topFree Y) S.X₃ n) :
    pullTop g (x.comp hS.extClass rfl) = (pullTop g x).comp (hS.map_of_exact (oPull g)).extClass rfl := by
  rw [pullTop, pullTop, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm

variable {X Y' : TopCat.{0}} {Z : TopCat.{0}} (i : Z ⟶ X) (hi : IsFiniteClosed i) (hinj : Function.Injective i)
  (F : OSh X) (g : Y' ⟶ X)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
