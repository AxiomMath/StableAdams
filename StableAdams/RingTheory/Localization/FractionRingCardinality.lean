module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped TensorProduct

universe u v w x y

theorem fraction_injection_whole_r1 :
    (∀ (A : Type u) (K : Type v) [CommRing A] [Field K] [Algebra A K]
      [IsFractionRing A K],
      Function.Injective (algebraMap A K) ∧ (CharZero A → CharZero K)) ∧
    (∀ (A : Type u) [CommRing A] [IsDomain A],
      ∃ field : Field (FractionRing A),
        field = FractionRing.field A ∧
        field.toCommRing = (inferInstance : CommRing (FractionRing A)) ∧
        Function.Injective (algebraMap A (FractionRing A)) ∧
        (CharZero A → CharZero (FractionRing A))) := by
  constructor
  · intro A K _ _ _ _
    exact ⟨IsFractionRing.injective A K, fun _ ↦ IsFractionRing.charZero_of_isFractionRing A⟩
  · intro A _ _
    exact ⟨FractionRing.field A, rfl, rfl, IsFractionRing.injective A (FractionRing A),
      fun _ ↦ IsFractionRing.charZero_of_isFractionRing A⟩

theorem fraction_cardinality_whole_r1 :
    (∀ (A : Type u) [CommRing A] [IsDomain A],
      Cardinal.mk (FractionRing A) = Cardinal.mk A) ∧
    (∀ (A : Type u) (K : Type v) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
      [IsFractionRing A K],
      Cardinal.lift.{u} (Cardinal.mk K) = Cardinal.lift.{v} (Cardinal.mk A)) := by
  exact ⟨fun A _ _ ↦ Cardinal.mk_fractionRing A,
    fun A K _ _ _ _ _ ↦ IsFractionRing.lift_cardinalMk A K⟩
