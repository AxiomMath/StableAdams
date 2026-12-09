/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Sheets of a covering over small neighbourhoods

Let `f : E → X` be a covering map over `O` (`IsCoveringMapOn f O`), `y ∈ O` and `W ∋ y` open. Then:

* **`exists_sheets`**: there are an open `U` with `y ∈ U ⊆ W ∩ O` and open sheets `V x ⊆ f⁻¹ U`, one through each
  point `x` of the fibre `f⁻¹{y}`. The sheets are pairwise disjoint and cover `f⁻¹ U`, and `f` maps each one
  injectively onto `U`.

These are exactly the hypotheses of `push_germ_bijective` on the sheet family. The open `U` can be taken inside
any prescribed neighbourhood, so the sheets of `ν : {δ = 0} → ℂ^{m'}` over its covering locus give a basis
on which `ν_*` of a sheaf with bijective germs on the sheets has bijective germs.
-/

open Topology

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X} {O : Set X}

/-- **Small evenly covered neighbourhoods with their sheets.** -/
theorem exists_sheets (hf : IsCoveringMapOn f O) {y : X} (hy : y ∈ O) {W : Set X} (hW : IsOpen W)
    (hyW : y ∈ W) (hO : IsOpen O) :
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ U ⊆ W ∩ O ∧ ∃ V : f ⁻¹' {y} → Set E,
      (∀ x, IsOpen (V x)) ∧ (∀ x, x.1 ∈ V x) ∧ (∀ x, V x ⊆ f ⁻¹' U) ∧
      (∀ z, f z ∈ U → ∃ x, z ∈ V x) ∧ (∀ a b, a ≠ b → Disjoint (V a) (V b)) ∧
      (∀ x, Set.InjOn f (V x)) ∧ (∀ x, f '' V x = U) := by
  obtain ⟨hdisc, U₀, hyU₀, hU₀, hfU₀, H, hH⟩ := hf y hy
  let U : Set X := U₀ ∩ W ∩ O
  have hU : IsOpen U := (hU₀.inter hW).inter hO
  have hyU : y ∈ U := ⟨⟨hyU₀, hyW⟩, hy⟩
  have hfib : ∀ x : f ⁻¹' {y}, x.1 ∈ f ⁻¹' U₀ := fun x => by
    change f x.1 ∈ U₀
    rw [show f x.1 = y from x.2]
    exact hyU₀
  let c : f ⁻¹' {y} → f ⁻¹' {y} := fun x => (H ⟨x.1, hfib x⟩).2
  let S : f ⁻¹' {y} → Set (f ⁻¹' U₀) := fun x => {w | f w.1 ∈ U ∧ (H w).2 = c x}
  have hS : ∀ x, IsOpen (S x) := fun x => by
    have h1 : IsOpen {w : f ⁻¹' U₀ | f w.1 ∈ U} := hU.preimage (by
      have : Continuous fun w : f ⁻¹' U₀ => ((H w).1 : X) := continuous_subtype_val.comp
        (continuous_fst.comp H.continuous)
      exact this.congr fun w => hH w)
    have h2 : IsOpen {w : f ⁻¹' U₀ | (H w).2 = c x} :=
      (isOpen_discrete {c x}).preimage (continuous_snd.comp H.continuous)
    exact h1.inter h2
  let V : f ⁻¹' {y} → Set E := fun x => Subtype.val '' S x
  have hfst : ∀ w : f ⁻¹' U₀, ((H w).1 : X) = f w.1 := hH
  -- points of a common sheet with the same image coincide
  have hinj : ∀ w₁ w₂ : f ⁻¹' U₀, f w₁.1 = f w₂.1 → (H w₁).2 = (H w₂).2 → w₁ = w₂ := fun w₁ w₂ h1 h2 =>
    H.injective (Prod.ext (Subtype.ext ((hfst w₁).trans (h1.trans (hfst w₂).symm))) h2)
  refine ⟨U, hU, hyU, fun z hz => ⟨hz.1.2, hz.2⟩, V, fun x => hfU₀.isOpenMap_subtype_val _ (hS x),
    fun x => ⟨⟨x.1, hfib x⟩, ⟨by rw [show f x.1 = y from x.2]; exact hyU, rfl⟩, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨w, hw, rfl⟩
    exact hw.1
  · intro z hz
    have hz₀ : z ∈ f ⁻¹' U₀ := hz.1.1
    let e : f ⁻¹' U₀ := H.symm (⟨y, hyU₀⟩, (H ⟨z, hz₀⟩).2)
    have he : f e.1 = y := by
      have h := hfst e
      rw [H.apply_symm_apply] at h
      exact h.symm
    refine ⟨⟨e.1, he⟩, ⟨⟨z, hz₀⟩, ⟨hz, ?_⟩, rfl⟩⟩
    change (H ⟨z, hz₀⟩).2 = (H ⟨e.1, hfib ⟨e.1, he⟩⟩).2
    have hee : (⟨e.1, hfib ⟨e.1, he⟩⟩ : f ⁻¹' U₀) = e := rfl
    rw [hee, H.apply_symm_apply]
  · intro a b hab
    rw [Set.disjoint_left]
    rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hw₁₂⟩
    apply hab
    have hw : w₁ = w₂ := Subtype.ext hw₁₂.symm
    have hc : c a = c b := hw₁.2.symm.trans (hw ▸ hw₂.2)
    have h := hinj ⟨a.1, hfib a⟩ ⟨b.1, hfib b⟩
      ((show f a.1 = y from a.2).trans (show f b.1 = y from b.2).symm) hc
    exact Subtype.ext (congrArg (fun w : f ⁻¹' U₀ => w.1) h)
  · rintro x z₁ ⟨w₁, hw₁, rfl⟩ z₂ ⟨w₂, hw₂, rfl⟩ h
    exact congrArg Subtype.val (hinj w₁ w₂ h (hw₁.2.trans hw₂.2.symm))
  · intro x
    ext u
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact hw.1
    · intro hu
      let w : f ⁻¹' U₀ := H.symm (⟨u, hu.1.1⟩, c x)
      have hw : f w.1 = u := by
        have h := hfst w
        rw [H.apply_symm_apply] at h
        exact h.symm
      refine ⟨w.1, ⟨w, ⟨by rw [hw]; exact hu, by rw [H.apply_symm_apply]⟩, rfl⟩, hw⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
