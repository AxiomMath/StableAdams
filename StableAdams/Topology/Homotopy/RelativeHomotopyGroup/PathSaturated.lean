module

import all TauCeti.Topology.Homotopy.GenLoop.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

theorem pathSaturated_homotopyGroup_bijective {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : ∀ x ∈ S, pathComponent x ⊆ S) (b : S) (j : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (j+1))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S,X)) (x := b) rfl) := by
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  constructor
  · intro a a' eqn
    induction a using Quotient.inductionOn with | h p => ?_
    induction a' using Quotient.inductionOn with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact eqn
    have mem (s : I) (x : I^(Fin (j+1))) : H (s,x) ∈ S := by
      have h := (PathConnectedSpace.joined (0 : I) s).map
        (H.continuous.comp (continuous_id.prodMk (continuous_const (y := x))))
      apply hS (H (0,x)) _ h
      rw [H.apply_zero]
      exact (p.val x).property
    apply Quotient.sound
    exact ⟨{ toFun := fun z => ⟨H z, mem z.1 z.2⟩
             continuous_toFun := H.continuous.subtype_mk _
             map_zero_left := fun x => Subtype.ext (H.apply_zero x)
             map_one_left := fun x => Subtype.ext (H.apply_one x)
             prop' := fun s x hx => Subtype.ext (H.eq_fst s hx) }⟩
  · intro a
    induction a using Quotient.inductionOn with | h p => ?_
    have mem (x : I^(Fin (j+1))) : p.val x ∈ S := by
      have h := (PathConnectedSpace.joined (0 : I^(Fin (j+1))) x).map p.val.continuous
      apply hS (p.val 0) _ h
      rw [p.2 0 ⟨0, Or.inl rfl⟩]
      exact b.property
    let q : Ω^ (Fin (j+1)) S b := ⟨⟨fun x => ⟨p.val x, mem x⟩, p.val.continuous.subtype_mk _⟩,
      fun x hx => Subtype.ext (p.2 x hx)⟩
    exact ⟨⟦q⟧, congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ => rfl)⟩

open Topology

universe u v

end StableAdams.PLocalPicardGroup.HomotopyExcision
