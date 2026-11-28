module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pushouts

@[expose] public section

/-!
# Pasting a mono pushout over a pullback

Given a commutative diagram with three rows `A → X`, `A' → X'`, `B → Y` whose horizontal maps
are monomorphisms, if the top square is a pushout and the outer rectangle is a pullback, then the
bottom square is a pullback, first for
types and then for simplicial sets (degreewise).
-/

open CategoryTheory Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

section Types

variable {A X A' X' B Y : Type u} {i : A ⟶ X} {i' : A' ⟶ X'} {j : B ⟶ Y}
  {a : A ⟶ A'} {x : X ⟶ X'} {a' : A' ⟶ B} {x' : X' ⟶ Y}

/-- **Pasting** for types. -/
theorem Types.isPullback_bottom_of_pushout_top (hi' : Function.Injective i')
    (hj : Function.Injective j) (htop : IsPushout i a x i')
    (hbot : i' ≫ x' = a' ≫ j) (hrect : IsPullback i (a ≫ a') (x ≫ x') j) :
    IsPullback i' a' x' j := by
  rw [Types.isPullback_iff] at hrect ⊢
  refine ⟨hbot, fun p q ⟨h₁, _⟩ => hi' h₁, fun x₂ b hx => ?_⟩
  rcases Types.eq_or_eq_of_isPushout htop x₂ with ⟨ξ, rfl⟩ | ⟨α', rfl⟩
  · obtain ⟨α, hα₁, hα₂⟩ := hrect.2.2 ξ b hx
    refine ⟨a α, ?_, hα₂⟩
    rw [← hα₁]
    exact (ConcreteCategory.congr_hom htop.w α).symm
  · refine ⟨α', rfl, hj ?_⟩
    have := ConcreteCategory.congr_hom hbot α'
    exact this.symm.trans hx

end Types

section SSet

variable {A X A' X' B Y : SSet.{u}} {i : A ⟶ X} {i' : A' ⟶ X'} {j : B ⟶ Y}
  {a : A ⟶ A'} {x : X ⟶ X'} {a' : A' ⟶ B} {x' : X' ⟶ Y}

/-- **Pasting** for simplicial sets. -/
theorem SSet.isPullback_bottom_of_pushout_top [Mono i'] [Mono j] (htop : IsPushout i a x i')
    (hbot : i' ≫ x' = a' ≫ j) (hrect : IsPullback i (a ≫ a') (x ≫ x') j) :
    IsPullback i' a' x' j := by
  refine ⟨⟨hbot⟩, ⟨evaluationJointlyReflectsLimits _ fun K => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ hbot).2 ?_
  have hi' : Function.Injective (i'.app K) := by
    have : Mono (i'.app K) := (NatTrans.mono_iff_mono_app i').1 inferInstance K
    exact (mono_iff_injective _).1 this
  have hj : Function.Injective (j.app K) := by
    have : Mono (j.app K) := (NatTrans.mono_iff_mono_app j).1 inferInstance K
    exact (mono_iff_injective _).1 this
  have htopK := htop.map ((evaluation _ _).obj K)
  have hrectK := hrect.map ((evaluation _ _).obj K)
  simp only [evaluation_obj_map, NatTrans.comp_app] at htopK hrectK
  exact (Types.isPullback_bottom_of_pushout_top hi' hj htopK
    (by simpa using congrArg (fun φ => φ.app K) hbot) hrectK).isLimit

end SSet

end StableAdams.GammaSpaceHomotopyTheory
