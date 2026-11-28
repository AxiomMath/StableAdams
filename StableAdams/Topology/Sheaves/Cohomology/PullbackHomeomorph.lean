/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inverse image along the identity

* `eq_zero_of_comp_mk₀_iso'`: postcomposition with an isomorphism detects vanishing of `Ext`
  classes;
* **`pullIdIso : (𝟙 X)^* ≅ 𝟭`** (uniqueness of left adjoints).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
 StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

universe w u v

/-- Postcomposition with an isomorphism detects vanishing. -/
lemma eq_zero_of_comp_mk₀_iso' {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y Y' : C}
    (ψ : Y ≅ Y') {n : ℕ} (y : Ext.{w} X Y n) (h : y.comp (Ext.mk₀ ψ.hom) (add_zero n) = 0) : y = 0 := by
  have h1 := congrArg (fun z => z.comp (Ext.mk₀ ψ.inv) (add_zero n)) h
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id,
    Ext.zero_comp] at h1
  exact h1

variable {X Y : TopCat.{0}}

/-- `(𝟙 X)^* ≅ 𝟭`. -/
def pullIdIso (X : TopCat.{0}) : oPull (𝟙 X) ≅ 𝟭 (OSh X) :=
  (oAdj (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight (Iso.refl _))

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
