/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Functoriality of `Ext.mapExactFunctor` in the exact functor

Mathlib's `Ext.mapExactFunctor F` (the action of an exact functor `F` on `Ext` groups) has no lemmas about
composite or isomorphic functors. For a source category with enough injectives we prove, by dimension shifting
along injective embeddings `Y ↪ I` (every class of degree `n + 1` is `e' · δ` for the connecting class `δ` of
`0 → Y → I → I/Y → 0`, **`exists_comp_extClass`**) and induction on the degree, using
`mapExactFunctor_mk₀`, `mapExactFunctor_comp`, `mapExactFunctor_extClass` and `extClass_naturality`:

* **`mapExactFunctor_mapExactFunctor`**: `(e.map F₁).map F₂ = e.map (F₁ ⋙ F₂)`;
* **`mapExactFunctor_iso`**: for `α : F ≅ F'`, `e.map F' = α⁻¹_X · e.map F · α_Y`.
-/

noncomputable section

open CategoryTheory Limits Abelian

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

universe w w' w'' u u' u'' v v' v''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

/-- **Dimension shifting**: every class of degree `n + 1` is a Yoneda product with the connecting class of an
injective embedding. -/
lemma exists_comp_extClass {X Y : C} {n : ℕ} (e : Ext.{w} X Y (n + 1)) :
    ∃ (hS : (ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)).ShortExact)
      (e' : Ext.{w} X (cokernel (Injective.ι Y)) n), e'.comp hS.extClass rfl = e := by
  let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨e', he'⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _) rfl
  exact ⟨hS, e', he'⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- **`mapExactFunctor` of a composite functor.** -/
theorem mapExactFunctor_mapExactFunctor (F₁ : C ⥤ D) [F₁.Additive] [PreservesFiniteLimits F₁]
    [PreservesFiniteColimits F₁] (F₂ : D ⥤ E) [F₂.Additive] [PreservesFiniteLimits F₂]
    [PreservesFiniteColimits F₂] (X : C) :
    ∀ (n : ℕ) (Y : C) (e : Ext.{w} X Y n),
      (e.mapExactFunctor F₁).mapExactFunctor F₂ = (e.mapExactFunctor (F₁ ⋙ F₂) : Ext.{w''} _ _ n)
  | 0, Y, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    rfl
  | n + 1, Y, e => by
    obtain ⟨hS, e', rfl⟩ := exists_comp_extClass e
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass,
      mapExactFunctor_mapExactFunctor F₁ F₂ X n _ e']

/-- **`mapExactFunctor` of isomorphic functors.** -/
theorem mapExactFunctor_iso {F F' : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (α : F ≅ F') (X : C) :
    ∀ (n : ℕ) (Y : C) (e : Ext.{w} X Y n),
      (e.mapExactFunctor F' : Ext.{w'} _ _ n) = (Ext.mk₀ (α.inv.app X)).comp
        ((e.mapExactFunctor F).comp (Ext.mk₀ (α.hom.app Y)) (add_zero n)) (zero_add n)
  | 0, Y, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      NatIso.naturality_1]
  | n + 1, Y, e => by
    obtain ⟨hS, e', rfl⟩ := exists_comp_extClass e
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass, mapExactFunctor_iso α X n _ e']
    have hnat := (hS.map_of_exact F).extClass_naturality (hS.map_of_exact F')
      ((ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)).mapNatTrans α.hom)
    rw [Ext.comp_assoc (Ext.mk₀ (α.inv.app X)) ((e'.mapExactFunctor F).comp (Ext.mk₀ _) (add_zero n))
      (hS.map_of_exact F').extClass (zero_add n) rfl (by omega), Ext.comp_assoc_of_second_deg_zero]
    erw [← hnat]
    rw [← Ext.comp_assoc_of_third_deg_zero]
    rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
