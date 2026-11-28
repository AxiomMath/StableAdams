/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.Devissage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of sheaf cohomology along nested opens, through a short exact sequence

Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short exact sequence of abelian sheaves on `X` and `V ≤ U` opens. Restriction
`extRes : H^n(U; F) ⟶ H^n(V; F)` commutes with the long exact sequences (postcomposition,
`extRes_comp_right`). The four lemma gives the behaviour of restriction on `F₁` in degree `n + 1` from its behaviour
on `F₂` and `F₃`:

* **`extRes_injective_of_shortExact`**: injective on `H^{n+1}(-; F₁)` if injective on `H^{n+1}(-; F₂)`, surjective
  on `H^n(-; F₂)` and injective on `H^n(-; F₃)`;
* **`extRes_surjective_of_shortExact`**: surjective on `H^{n+1}(-; F₁)` if surjective on `H^{n+1}(-; F₂)`,
  injective on `H^{n+1}(-; F₃)` and surjective on `H^n(-; F₃)`.

For the restriction sequence `0 ⟶ j_! k ⟶ k ⟶ i_* k ⟶ 0` of a closed stratum and `U = σ⁻¹N ⊇ V = σ⁻¹W`, this
reduces local constancy of `R¹ σ_*(j_! k)` to that of `σ_* k`, `R¹ σ_* k` (the Serre locus) and the stratum part.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X : TopCat.{u}} {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) {V U : Opens X} (h : V ≤ U)

lemma extRes_add {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {m : ℕ}
    (x y : Ext.{u} (freeOpen U) F m) : extRes h (x + y) = extRes h x + extRes h y :=
  Ext.comp_add _ _ _ _

lemma extRes_sub {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {m : ℕ}
    (x y : Ext.{u} (freeOpen U) F m) : extRes h (x - y) = extRes h x - extRes h y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, extRes_add, extRes, extRes, extRes, Ext.comp_neg]

lemma extRes_zero {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {m : ℕ} :
    extRes h (0 : Ext.{u} (freeOpen U) F m) = 0 :=
  Ext.comp_zero _ _ _ _ _

include hS in
/-- **Injectivity of restriction on `H^{n+1}(-; F₁)`.** -/
theorem extRes_injective_of_shortExact (n : ℕ)
    (h₂ : Function.Injective (extRes h : Ext.{u} (freeOpen U) S.X₂ (n + 1) → _))
    (h₂' : Function.Surjective (extRes h : Ext.{u} (freeOpen U) S.X₂ n → _))
    (h₃ : Function.Injective (extRes h : Ext.{u} (freeOpen U) S.X₃ n → _)) :
    Function.Injective (extRes h : Ext.{u} (freeOpen U) S.X₁ (n + 1) → _) := by
  have key : ∀ c : Ext.{u} (freeOpen U) S.X₁ (n + 1), extRes h c = 0 → c = 0 := by
    intro c hc
    have hf : c.comp (Ext.mk₀ S.f) (add_zero _) = 0 := h₂ (by
      rw [extRes_comp_right, hc, Ext.zero_comp, extRes_zero])
    obtain ⟨s, rfl⟩ := Ext.covariant_sequence_exact₁ (freeOpen U) hS c hf rfl
    have hs : (extRes h s).comp hS.extClass rfl = 0 := by rw [← extRes_comp_right, hc]
    obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ (freeOpen V) hS (extRes h s) rfl hs
    obtain ⟨t', rfl⟩ := h₂' t
    have hst : s = t'.comp (Ext.mk₀ S.g) (add_zero _) := h₃ (by rw [extRes_comp_right, ht])
    rw [hst, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  intro x y hxy
  exact sub_eq_zero.1 (key _ (by rw [extRes_sub, hxy, sub_self]))

include hS in
/-- **Surjectivity of restriction on `H^{n+1}(-; F₁)`.** -/
theorem extRes_surjective_of_shortExact (n : ℕ)
    (h₂ : Function.Surjective (extRes h : Ext.{u} (freeOpen U) S.X₂ (n + 1) → _))
    (h₃ : Function.Injective (extRes h : Ext.{u} (freeOpen U) S.X₃ (n + 1) → _))
    (h₃' : Function.Surjective (extRes h : Ext.{u} (freeOpen U) S.X₃ n → _)) :
    Function.Surjective (extRes h : Ext.{u} (freeOpen U) S.X₁ (n + 1) → _) := by
  intro d
  obtain ⟨e, he⟩ := h₂ (d.comp (Ext.mk₀ S.f) (add_zero _))
  have heg : e.comp (Ext.mk₀ S.g) (add_zero _) = 0 := by
    apply h₃
    rw [extRes_comp_right, he, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero,
      Ext.comp_zero, extRes_zero]
  obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₂ (freeOpen U) hS e heg
  have hd : (d - extRes h c).comp (Ext.mk₀ S.f) (add_zero _) = 0 := by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← extRes_comp_right, he, add_neg_cancel]
  obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₁ (freeOpen V) hS (d - extRes h c) hd rfl
  obtain ⟨s', rfl⟩ := h₃' s
  refine ⟨c + s'.comp hS.extClass rfl, ?_⟩
  rw [extRes_add, extRes_comp_right, hs, add_sub_cancel]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
