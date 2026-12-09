/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Transport of `Ext` classes along an exact functor

Let `G : C ⥤ D` be an exact additive functor of abelian categories and `α : A' ⟶ G A`. The
transport `tr` sends `y : Ext A Y k` to `α^* (G y) : Ext A' (G Y) k`, where `G y` is Mathlib's
`Ext.mapExactFunctor`. It is compatible with composition on the right (`tr_comp`).
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {R : CochainComplex C ℕ} {R' : CochainComplex D ℕ} {F : C} {F' : D}
  {η : F ⟶ R.X 0} {wη : η ≫ R.d 0 1 = 0} {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}
  (φ : ∀ n, G.obj (R.X n) ⟶ R'.X n)
  (hφ : ∀ n, G.map (R.d n (n + 1)) ≫ φ (n + 1) = φ n ≫ R'.d n (n + 1))
  (ψ : G.obj F ⟶ F') (hψ : ψ ≫ η' = G.map η ≫ φ 0)
  (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

variable [HasExt.{w} C] [HasExt.{w'} D] (A : C) (A' : D) (α : A' ⟶ G.obj A)

/-- Transport of an `Ext` class: `y ↦ α^* (G y)`. -/
abbrev tr {Y : C} {k : ℕ} (y : Ext.{w} A Y k) : Ext.{w'} A' (G.obj Y) k :=
  (Ext.mk₀ α).comp (y.mapExactFunctor G) (zero_add k)

lemma tr_comp {Y Z : C} {a b c : ℕ} (y : Ext.{w} A Y a) (z : Ext.{w} Y Z b) (h : a + b = c) :
    tr G A A' α (y.comp z h) = (tr G A A' α y).comp (z.mapExactFunctor G) h := by
  rw [tr, Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ (zero_add a) h (by omega)]

variable (hacyc : ∀ p q, ∀ x : Ext.{w} A (R.X p) (q + 1), x = 0)
  (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
  (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc' : ∀ p q, ∀ x : Ext.{w'} A' (R'.X p) (q + 1), x = 0)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact
