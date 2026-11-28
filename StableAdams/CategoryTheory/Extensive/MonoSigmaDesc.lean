module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A monomorphism criterion for maps out of finite coproducts

In a finitary extensive category, `Sigma.desc c` is mono if every `c i` is mono and the
components are disjoint over the target.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [FinitaryExtensive C]

lemma hom_ext_of_isIso_sigmaDesc {α : Type} [Finite α] {T Z : C} {P : α → C} (π : ∀ a, P a ⟶ T)
    [IsIso (Sigma.desc π)] {u v : T ⟶ Z} (h : ∀ a, π a ≫ u = π a ≫ v) : u = v := by
  rw [← cancel_epi (Sigma.desc π)]
  exact Sigma.hom_ext _ _ fun a => by simpa using h a

lemma isIso_sigmaDesc_pullbackFst {α : Type} [Finite α] {T : C} {X : α → C} (f : T ⟶ ∐ X) :
    IsIso (Sigma.desc fun a => pullback.fst f (Sigma.ι X a)) :=
  FinitaryPreExtensive.isIso_sigmaDesc_fst (Sigma.ι X) f (by
    rw [show Sigma.desc (Sigma.ι X) = 𝟙 _ from Sigma.hom_ext _ _ (by simp)]; infer_instance)

lemma mono_sigmaDesc {α : Type} [Finite α] {X : α → C} {Y : C} (c : ∀ a, X a ⟶ Y)
    [∀ a, Mono (c a)]
    (hdisj : ∀ a b, a ≠ b → ∀ {T : C} (x : T ⟶ X a) (y : T ⟶ X b), x ≫ c a = y ≫ c b →
      Nonempty (IsInitial T)) :
    Mono (Sigma.desc c) := by
  constructor
  intro T f g hfg
  have := isIso_sigmaDesc_pullbackFst f
  apply hom_ext_of_isIso_sigmaDesc (fun a => pullback.fst f (Sigma.ι X a))
  intro a
  have := isIso_sigmaDesc_pullbackFst (pullback.fst f (Sigma.ι X a) ≫ g)
  apply hom_ext_of_isIso_sigmaDesc
    (fun b => pullback.fst (pullback.fst f (Sigma.ι X a) ≫ g) (Sigma.ι X b))
  intro b
  set p := pullback.fst (pullback.fst f (Sigma.ι X a) ≫ g) (Sigma.ι X b)
  set x := p ≫ pullback.snd f (Sigma.ι X a)
  set y := pullback.snd (pullback.fst f (Sigma.ι X a) ≫ g) (Sigma.ι X b)
  have hf : p ≫ pullback.fst f (Sigma.ι X a) ≫ f = x ≫ Sigma.ι X a := by
    rw [pullback.condition, Category.assoc]
  have hg : p ≫ pullback.fst f (Sigma.ι X a) ≫ g = y ≫ Sigma.ι X b := pullback.condition
  have hxy : x ≫ c a = y ≫ c b := by
    have e1 : x ≫ c a = (x ≫ Sigma.ι X a) ≫ Sigma.desc c := by
      rw [Category.assoc x (Sigma.ι X a), Sigma.ι_desc]
    have e2 : y ≫ c b = (y ≫ Sigma.ι X b) ≫ Sigma.desc c := by
      rw [Category.assoc y (Sigma.ι X b), Sigma.ι_desc]
    rw [e1, e2, ← hf, ← hg]
    simp only [Category.assoc, hfg]
  by_cases hab : a = b
  · subst hab
    have : x = y := (cancel_mono (c a)).mp hxy
    rw [hf, hg, this]
  · obtain ⟨hT⟩ := hdisj a b hab x y hxy
    exact hT.hom_ext _ _

end StableAdams.AlgebraicPermutativeCategories
