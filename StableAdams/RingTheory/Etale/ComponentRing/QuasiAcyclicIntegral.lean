module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Henselian local rings along ring isomorphisms; finitely generated subalgebras

* `HenselianLocalRing.of_ringEquiv`: henselian local rings transport along ring isomorphisms.
* `FGSub.Idx A B`: the finitely generated `A`-subalgebras of `B`, a nonempty directed order.
-/

noncomputable section

universe u

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

/-- Henselian local rings transport along ring isomorphisms. -/
theorem HenselianLocalRing.of_ringEquiv {S S' : Type*} [CommRing S] [CommRing S']
    [HenselianLocalRing S] (e : S ≃+* S') : HenselianLocalRing S' := by
  have : Nontrivial S' := e.injective.nontrivial
  have : IsLocalRing S' := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  have hm : ∀ x : S', x ∈ maximalIdeal S' ↔ e.symm x ∈ maximalIdeal S := fun x => by
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hev : ∀ y : S', eval (e.symm y) (f.map e.symm.toRingHom) = e.symm (eval y f) := fun y =>
    eval_map_apply e.symm.toRingHom y
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom) (hf.map _)
    (e.symm a₀) (by rw [hev, ← hm]; exact h₁) (by
      have hd : eval (e.symm a₀) (derivative (f.map e.symm.toRingHom)) =
          e.symm (eval a₀ (derivative f)) := by
        rw [derivative_map]; exact eval_map_apply e.symm.toRingHom a₀
      rw [hd]; exact h₂.map e.symm)
  refine ⟨e a, ?_, ?_⟩
  · have h := ha.eq_zero
    rw [show a = e.symm (e a) by simp, hev] at h
    rw [IsRoot.def]
    simpa using h
  · rw [hm, map_sub, RingEquiv.symm_apply_apply]; exact ha'

namespace FGSub

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The finitely generated subalgebras. -/
abbrev Idx : Type u := {S : Subalgebra A B // S.FG}

instance : IsDirected (Idx A B) (· ≤ ·) where
  directed a b := ⟨⟨a.1 ⊔ b.1, a.2.sup b.2⟩, (le_sup_left : a.1 ≤ a.1 ⊔ b.1),
    (le_sup_right : b.1 ≤ a.1 ⊔ b.1)⟩

instance : Nonempty (Idx A B) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

end FGSub

end StableAdams.EtaleHomotopyType
