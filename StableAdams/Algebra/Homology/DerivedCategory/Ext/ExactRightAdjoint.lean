/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# `Ext` and adjunctions with an exact right adjoint

Let `L ⊣ R` be an adjunction between abelian categories, `L : D ⥤ C`, `R : C ⥤ D`, with `R` exact
(additive, preserving finite limits and colimits).

* `extAdjHom adj A B n : Ext^n(L A, B) →+ Ext^n(A, R B)`, `e ↦ η_A ∘ R(e)`, where `R(e)` is
  Mathlib's `Ext.mapExactFunctor` and `η` is the unit;
* `extAdjHom_mk₀`: in degree `0` it is the adjunction bijection `adj.homEquiv`;
* `extAdjHom_comp_mk₀`, `extAdjHom_comp_extClass`: it commutes with composition by morphisms and
  with the connecting classes of short exact sequences in the second variable;
* **`extAdjHom_bijective`**: if moreover `L` preserves monomorphisms and `C` has enough injectives,
  then `extAdjHom` is bijective in every degree. The proof dimension-shifts along an injective
  presentation `0 → B → I → B' → 0`. Here `R I` is injective **because `L` preserves
  monomorphisms** (`Adjunction.map_injective`); right-adjointness of `R` alone would not suffice;
* `extAdjEquiv`: the resulting additive equivalence.

This is the abstract form of the comparison `Ext^n(f^* A, F) ≅ Ext^n(A, f_* F)` for a finite
morphism `f` (exact `f_*`; mono-preserving `f^*`).
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] [HasExt.{w} C] [HasExt.{w'} D]

/-- **The adjunction map on `Ext`**: `e ↦ η_A ∘ R(e)`. -/
def extAdjHom (A : D) (B : C) (n : ℕ) : Ext.{w} (L.obj A) B n →+ Ext.{w'} A (R.obj B) n where
  toFun e := (Ext.mk₀ (adj.unit.app A)).comp (e.mapExactFunctor R) (zero_add n)
  map_zero' := by simp
  map_add' x y := by simp [Ext.comp_add]

lemma extAdjHom_apply (A : D) (B : C) (n : ℕ) (e : Ext.{w} (L.obj A) B n) :
    extAdjHom adj A B n e = (Ext.mk₀ (adj.unit.app A)).comp (e.mapExactFunctor R) (zero_add n) :=
  rfl

/-- In degree `0`, `extAdjHom` is the adjunction bijection. -/
lemma extAdjHom_mk₀ (A : D) (B : C) (g : L.obj A ⟶ B) :
    extAdjHom.{w, w'} adj A B 0 (Ext.mk₀ g) = Ext.mk₀ (adj.homEquiv _ _ g) := by
  rw [extAdjHom_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_unit]

/-- `extAdjHom` commutes with composition by a morphism in the second variable. -/
lemma extAdjHom_comp_mk₀ (A : D) {B B' : C} (g : B ⟶ B') {n : ℕ} (e : Ext.{w} (L.obj A) B n) :
    extAdjHom adj A B' n (e.comp (Ext.mk₀ g) (add_zero n)) =
      (extAdjHom adj A B n e).comp (Ext.mk₀ (R.map g)) (add_zero n) := by
  rw [extAdjHom_apply, extAdjHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- `extAdjHom` commutes with the connecting classes of short exact sequences. -/
lemma extAdjHom_comp_extClass (A : D) {S : ShortComplex C} (hS : S.ShortExact) {n m : ℕ}
    (h : n + 1 = m) (e : Ext.{w} (L.obj A) S.X₃ n) :
    extAdjHom adj A S.X₁ m (e.comp hS.extClass h) =
      (extAdjHom adj A S.X₃ n e).comp (hS.map_of_exact R).extClass h := by
  rw [extAdjHom_apply, extAdjHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add n) h (by lia)).symm

attribute [local instance] Ext.subsingleton_of_injective in
/-- **The adjunction map on `Ext` is bijective** (exact `R`, mono-preserving `L`, enough
injectives in `C`). -/
theorem extAdjHom_bijective [L.PreservesMonomorphisms] [EnoughInjectives C] (A : D) (B : C)
    (n : ℕ) : Function.Bijective (extAdjHom adj A B n) := by
  induction n generalizing B with
  | zero =>
    have e : ⇑(extAdjHom.{w, w'} adj A B 0) =
        Ext.homEquiv₀.symm ∘ adj.homEquiv _ _ ∘ Ext.homEquiv₀ := by
      funext x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective (L.obj A) B).2 x
      rw [extAdjHom_mk₀]
      simp [Ext.homEquiv₀]
    rw [e]
    exact Ext.homEquiv₀.symm.bijective.comp
      ((adj.homEquiv _ _).bijective.comp Ext.homEquiv₀.bijective)
  | succ n hn =>
    let I : InjectivePresentation B := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hI : Injective S.X₂ := I.injective
    have hRI : Injective (S.map R).X₂ := adj.map_injective _ I.injective
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdjHom adj A S.X₂ n) (extAdjHom adj A S.X₃ n) (extAdjHom adj A S.X₁ (n + 1))
      (AddMonoidHom.ext fun e => (extAdjHom_comp_mk₀ adj A S.g e).symm)
      (AddMonoidHom.ext fun e => (extAdjHom_comp_extClass adj A hS rfl e).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj A) hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A (hS.map_of_exact R) n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ (hS.map_of_exact R) y₁ (by subsingleton) rfl)

/-- **`Ext^n(L A, B) ≃+ Ext^n(A, R B)`** for an adjunction with exact right adjoint and
mono-preserving left adjoint. -/
def extAdjEquiv [L.PreservesMonomorphisms] [EnoughInjectives C] (A : D) (B : C) (n : ℕ) :
    Ext.{w} (L.obj A) B n ≃+ Ext.{w'} A (R.obj B) n :=
  AddEquiv.ofBijective (extAdjHom adj A B n) (extAdjHom_bijective adj A B n)

lemma extAdjEquiv_apply [L.PreservesMonomorphisms] [EnoughInjectives C] (A : D) (B : C) (n : ℕ)
    (e : Ext.{w} (L.obj A) B n) : extAdjEquiv adj A B n e = extAdjHom adj A B n e := rfl

section unit

variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The unit as a morphism of short complexes `S ⟶ R L S`. -/
@[simps]
def unitShortComplex (S : ShortComplex D) : S ⟶ (S.map L).map R where
  τ₁ := adj.unit.app S.X₁
  τ₂ := adj.unit.app S.X₂
  τ₃ := adj.unit.app S.X₃
  comm₁₂ := (adj.unit.naturality S.f).symm
  comm₂₃ := (adj.unit.naturality S.g).symm

attribute [local instance] Ext.subsingleton_of_injective in
/-- **Naturality of the unit on `Ext`**: for `x ∈ Ext^n(A, B)`,
`η_A ∘ R(L(x)) = x ∘ η_B`, where `L`, `R` act by `Ext.mapExactFunctor` (both are exact). -/
theorem ext_unit_naturality [EnoughInjectives D] {A B : D} {n : ℕ} (x : Ext.{w'} A B n) :
    (Ext.mk₀ (adj.unit.app A)).comp ((x.mapExactFunctor L).mapExactFunctor R) (zero_add n) =
      x.comp (Ext.mk₀ (adj.unit.app B)) (add_zero n) := by
  induction n generalizing B with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective A B).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg _ (adj.unit.naturality g).symm
  | succ n hn =>
    let I : InjectivePresentation B := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hI : Injective S.X₂ := I.injective
    obtain ⟨x', rfl⟩ := Ext.covariant_sequence_exact₁ A hS x (by subsingleton) rfl
    have hS' := (hS.map_of_exact L).map_of_exact R
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero]
    have hn' := hn x'
    have hnat := hS.extClass_naturality hS' (unitShortComplex adj S)
    simp only [unitShortComplex_τ₁, unitShortComplex_τ₃] at hnat
    calc (Ext.mk₀ (adj.unit.app A)).comp (((x'.mapExactFunctor L).mapExactFunctor R).comp
          hS'.extClass rfl) (zero_add (n + 1))
        = ((Ext.mk₀ (adj.unit.app A)).comp ((x'.mapExactFunctor L).mapExactFunctor R)
            (zero_add n)).comp hS'.extClass rfl :=
          (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm
      _ = (x'.comp (Ext.mk₀ (adj.unit.app S.X₃)) (add_zero n)).comp hS'.extClass rfl := by rw [hn']
      _ = x'.comp ((Ext.mk₀ (adj.unit.app S.X₃)).comp hS'.extClass (zero_add 1)) rfl :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = x'.comp (hS.extClass.comp (Ext.mk₀ (adj.unit.app S.X₁)) (add_zero 1)) rfl := by
          rw [hnat]

end unit

end Constructible

end StableAdams.EtaleHomotopyType
