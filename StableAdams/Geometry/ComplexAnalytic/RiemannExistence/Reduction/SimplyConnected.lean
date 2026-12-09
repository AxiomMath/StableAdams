module

public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of local homeomorphisms

`isOpenMap_of_section`: a continuous section of a local homeomorphism is an open map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section top

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A continuous section of a local homeomorphism is an open map. -/
lemma isOpenMap_of_section (hp : IsLocalHomeomorph p) {s : B → E} (hs : Continuous s)
    (hps : ∀ b, p (s b) = b) : IsOpenMap s := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨φ, hx, hφ⟩ := hp (s b)
  let V := U ∩ s ⁻¹' φ.source
  have hV : IsOpen V := hU.inter (φ.open_source.preimage hs)
  have h : φ.source ∩ p ⁻¹' V ⊆ s '' U := by
    rintro y ⟨hy, hyV⟩
    refine ⟨p y, hyV.1, ?_⟩
    refine φ.injOn hyV.2 hy ?_
    rw [← hφ, hps]
  refine Filter.mem_of_superset ?_ h
  refine (φ.open_source.inter (hV.preimage hp.continuous)).mem_nhds ⟨hx, ?_⟩
  refine ⟨?_, ?_⟩ <;> simp only [hps]
  · exact hb
  · exact hx

end top

end Artin

end StableAdams.EtaleHomotopyType
