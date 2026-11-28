/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The derived adjunction for exact adjoint functors

Let `L ⊣ R` be an adjunction of exact functors between abelian categories, where `R` preserves injective objects
and the target of `L` has enough injectives. Then for all `X`, `Y` and `n` the map

`Ext^n(X, R Y) ⟶ Ext^n(L X, Y)`, `y ↦ L(y) ∘ ε_Y`

is bijective (**`extAdj_bijective`**). The proof is the dimension-shifting argument of Mathlib's
`Functor.mapExt_bijective_of_preservesInjectiveObjects`: Mathlib's `extClass_naturality`, applied to the counit
`L R S ⟶ S` of an injective presentation `S`, together with the five lemma. The pinned Mathlib has no
`Adjunction.extEquiv`.

In the constructible dévissage it identifies `Ext^n(ℤ_X, i_* G)` with `Ext^n(i^* ℤ_X, G)` for the inclusion `i` of
the closed stratum. So a class with coefficients in `i_* G` vanishes exactly when its restriction to the stratum
does.

* `extAdj`, `extAdj_apply`, `extAdj_mk₀`, `extAdj_comp_mk₀`, `counitHom`, `extAdj_comp_extClass`,
  **`extAdj_bijective`**.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits Abelian

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [HasExt.{w} C] [HasExt.{w} D]

/-- `Ext^n(X, R Y) ⟶ Ext^n(L X, Y)`, `y ↦ L(y) ∘ ε_Y`. -/
def extAdj (X : C) (Y : D) (n : ℕ) : Ext.{w} X (R.obj Y) n →+ Ext.{w} (L.obj X) Y n where
  toFun y := (y.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.zero_comp]
  map_add' a b := by rw [Ext.mapExactFunctor_add, Ext.add_comp]

lemma extAdj_apply (X : C) (Y : D) (n : ℕ) (y : Ext.{w} X (R.obj Y) n) :
    extAdj adj X Y n y = (y.mapExactFunctor L).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n) := rfl

lemma extAdj_mk₀ (X : C) (Y : D) (f : X ⟶ R.obj Y) :
    extAdj adj X Y 0 (Ext.mk₀ f) = Ext.mk₀ ((adj.homEquiv X Y).symm f) := by
  rw [extAdj_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_counit]

/-- Naturality in `Y`. -/
lemma extAdj_comp_mk₀ (X : C) {Y Y' : D} (f : Y ⟶ Y') {n : ℕ} (y : Ext.{w} X (R.obj Y) n) :
    extAdj adj X Y' n (y.comp (Ext.mk₀ (R.map f)) (add_zero n)) =
      (extAdj adj X Y n y).comp (Ext.mk₀ f) (add_zero n) := by
  rw [extAdj_apply, extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 2
  exact adj.counit.naturality f

variable [R.Additive]

/-- The counit `L R S ⟶ S` as a morphism of short complexes. -/
@[simps]
def counitHom (S : ShortComplex D) : (S.map R).map L ⟶ S where
  τ₁ := adj.counit.app S.X₁
  τ₂ := adj.counit.app S.X₂
  τ₃ := adj.counit.app S.X₃
  comm₁₂ := (adj.counit.naturality S.f).symm
  comm₂₃ := (adj.counit.naturality S.g).symm

variable [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Compatibility with connecting maps. -/
lemma extAdj_comp_extClass (X : C) {S : ShortComplex D} (hS : S.ShortExact) {n : ℕ}
    (y : Ext.{w} X (R.obj S.X₃) n) :
    extAdj adj X S.X₁ (n + 1) (y.comp (hS.map_of_exact R).extClass rfl) =
      (extAdj adj X S.X₃ n y).comp hS.extClass rfl := by
  have hS' : ((S.map R).map L).ShortExact := (hS.map_of_exact R).map_of_exact L
  rw [extAdj_apply, extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega), Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) rfl]
  congr 1
  exact hS'.extClass_naturality hS (counitHom adj S)

variable [EnoughInjectives D] [R.PreservesInjectiveObjects]

attribute [local instance] Ext.subsingleton_of_injective in
/-- **The derived adjunction**: `Ext^n(X, R Y) ≃ Ext^n(L X, Y)` for exact adjoint functors, `R` preserving
injectives. -/
theorem extAdj_bijective (X : C) (Y : D) (n : ℕ) : Function.Bijective (extAdj adj X Y n) := by
  induction n generalizing Y with
  | zero =>
    constructor
    · intro a b hab
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X (R.obj Y)).2 a
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X (R.obj Y)).2 b
      rw [extAdj_mk₀, extAdj_mk₀] at hab
      rw [(adj.homEquiv X Y).symm.injective ((Ext.mk₀_bijective _ _).1 hab)]
    · intro b
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (L.obj X) Y).2 b
      exact ⟨Ext.mk₀ (adj.homEquiv X Y f), by rw [extAdj_mk₀, Equiv.symm_apply_apply]⟩
  | succ n hn =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hSR := hS.map_of_exact R
    have : Injective S.X₂ := I.injective
    have : Injective (S.map R).X₂ := Functor.PreservesInjectiveObjects.injective_obj I.injective
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdj adj X S.X₂ n) (extAdj adj X S.X₃ n) (extAdj adj X S.X₁ (n + 1))
      (by ext y; exact (extAdj_comp_mk₀ adj X S.g y).symm)
      (by ext y; exact (extAdj_comp_extClass adj X hS y).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' X hSR n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj X) hS n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hSR x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hS y₁ (by subsingleton) rfl)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
