/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Cohomology.Pullback
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting pulled-back classes along short exact sequences of coefficients

These are the homological steps of the constructible recursion for base-local killing. Let
`g : X ⟶ Y` be continuous, `U ⊆ Y` open and `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` a short exact sequence of abelian sheaves on
`Y`. Pullback is `extPull g` (through the exact `g^*`).

* **`extPull_comp_mk₀`**: `extPull` is natural in the coefficients;
* **`extPull_lift_of_quotient_zero`**: if the image of `x ∈ Ext^n(ℤ_U, F)` in `F''` dies after pullback, then the
  pullback of `x` comes from `g^* F'`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}} (g : X ⟶ Y)

/-- **`extPull` is natural in the coefficients.** -/
theorem extPull_comp_mk₀ (U : Opens Y) {F F' : OSh Y} (φ : F ⟶ F') {n : ℕ} (x : Ext.{0} (freeOpen U) F n) :
    extPull g U F' n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (extPull g U F n x).comp (Ext.mk₀ ((oPull g).map φ)) (add_zero n) := by
  rw [extPull_apply, extPull_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

/-- **Lifting along the subsheaf after pullback.** -/
theorem extPull_lift_of_quotient_zero (U : Opens Y) {S : ShortComplex (OSh Y)} (hS : S.ShortExact) {n : ℕ}
    (x : Ext.{0} (freeOpen U) S.X₂ n)
    (hx : extPull g U S.X₃ n (x.comp (Ext.mk₀ S.g) (add_zero n)) = 0) :
    ∃ x₁ : Ext.{0} (freeOpen ((Opens.map g).obj U)) ((oPull g).obj S.X₁) n,
      x₁.comp (Ext.mk₀ ((oPull g).map S.f)) (add_zero n) = extPull g U S.X₂ n x := by
  have hS' := hS.map_of_exact (oPull g)
  rw [extPull_comp_mk₀] at hx
  exact Ext.covariant_sequence_exact₂ _ hS' (extPull g U S.X₂ n x) hx

variable {X' : TopCat.{0}} (g' : X' ⟶ X)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
