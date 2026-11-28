/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

@[expose] public section

/-!
# Naturality of `Ext.mapExactFunctor` in natural transformations

Let `Φ, Ψ : C ⥤ D` be exact functors between abelian categories, `α : Φ ⟶ Ψ`, and suppose `C` has enough injectives.

* **`mapExactFunctor_natTrans`**: for every `x ∈ Ext^n(X, Y)`,
  `Φ(x) ∘ α_Y = α_X ∘ Ψ(x)` in `Ext^n(Φ X, Ψ Y)`.

The proof is by induction on `n`. In degree `0` it is the naturality of `α`. In degree `n + 1`, embed `Y` in an
injective `I` with cokernel `Q`, write `x = x' ∘ δ` with `δ` the class of `0 → Y → I → Q → 0` (Mathlib
`covariant_sequence_exact₁`, since `Ext^{n+1}(X, I) = 0`), and use `extClass_naturality` for the morphism of short
exact sequences that `α` induces.

This is the input for transporting Ext classes along the FA-B base-change isomorphism
`g^* f_* ⟶ g'^* f'_*` (`isIso_bc_closedSq`), i.e. the Ext-level transfer of killing from the bad locus to
étale neighbourhoods of the base.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
  {Φ Ψ : C ⥤ D} [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (α : Φ ⟶ Ψ)

/-- The morphism of short complexes induced by a natural transformation. -/
def natTransShortComplexMap (S : ShortComplex C) : S.map Φ ⟶ S.map Ψ where
  τ₁ := α.app S.X₁
  τ₂ := α.app S.X₂
  τ₃ := α.app S.X₃
  comm₁₂ := (α.naturality S.f).symm
  comm₂₃ := (α.naturality S.g).symm

/-- **`Ext.mapExactFunctor` is natural in natural transformations of exact functors.** -/
theorem mapExactFunctor_natTrans (n : ℕ) : ∀ {X Y : C} (x : Ext.{w} X Y n),
    (x.mapExactFunctor Φ).comp (Ext.mk₀ (α.app Y)) (add_zero n) =
      (Ext.mk₀ (α.app X)).comp (x.mapExactFunctor Ψ) (zero_add n) := by
  induction n with
  | zero =>
    intro X Y x
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      α.naturality]
  | succ n ih =>
    intro X Y x
    let S : ShortComplex C := ShortComplex.cokernelSequence (Injective.ι Y)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (inferInstanceAs (Mono (Injective.ι Y))) (inferInstanceAs (Epi (cokernel.π (Injective.ι Y))))
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under Y))
    suffices H : ∀ z : Ext.{w} X S.X₁ (n + 1),
        (z.mapExactFunctor Φ).comp (Ext.mk₀ (α.app S.X₁)) (add_zero (n + 1)) =
          (Ext.mk₀ (α.app X)).comp (z.mapExactFunctor Ψ) (zero_add (n + 1)) from H x
    intro z
    have h0 : z.comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨x', rfl⟩ := Ext.covariant_sequence_exact₁ X hS z h0 rfl
    have hΦ := hS.map_of_exact Φ
    have hΨ := hS.map_of_exact Ψ
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    rw [Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)]
    have hnat := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact Φ) (hS.map_of_exact Ψ)
      (natTransShortComplexMap α S)
    change (hS.map_of_exact Φ).extClass.comp (Ext.mk₀ (α.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (α.app S.X₃)).comp (hS.map_of_exact Ψ).extClass (zero_add 1) at hnat
    rw [hnat, ← Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega), ih x',
      Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
