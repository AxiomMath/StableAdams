module

public import Mathlib.RingTheory.WittVector.Defs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

theorem algebraic_witt_whole_r1 :
    ∀ (R : Type u) (q : ℕ),
    (∀ x : WittVector q R, WittVector.mk q x.coeff = x) ∧
    (∀ a : ℕ → R, (WittVector.mk q a).coeff = a) ∧
    Function.Bijective (WittVector.mk q : (ℕ → R) → WittVector q R) ∧
    Function.Bijective (WittVector.coeff : WittVector q R → ℕ → R) := by
  intro R q
  have hm : Function.LeftInverse (WittVector.mk q) (WittVector.coeff (p := q) (R := R)) :=
    fun x ↦ WittVector.ext (fun _ ↦ rfl)
  have hc : Function.LeftInverse (WittVector.coeff (p := q) (R := R)) (WittVector.mk q) :=
    WittVector.coeff_mk q
  exact ⟨hm, hc, ⟨hc.injective, hm.surjective⟩, ⟨hm.injective, hc.surjective⟩⟩
