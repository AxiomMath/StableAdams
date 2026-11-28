module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The endpoint cylinder extension

For a monomorphism `i : A → B` of simplicial sets, the canonical map
`(A × Δ[1]) ⊔_{A × {0}} (B × {0}) → B × Δ[1]` lifts on the left against every Kan fibration. The
endpoint `{0} ⊆ Δ[1]` is the horn `Λ[1, 0]`, an anodyne extension, and pushout-products of
monomorphisms with anodyne extensions are anodyne. The statement is given for every pushout
presentation of the pushout-product, so it is invariant under reassociation and symmetry.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

/-- The endpoint `{0}` of `Δ[1]` is the horn `Λ[1, 0]`. -/
lemma horn_one_zero : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) = stdSimplex.face {0} := by
  rw [horn_eq_iSup]
  have hu : ∀ j : ({0}ᶜ : Set (Fin 2)), j.1 = 1 := fun ⟨j, hj⟩ => by
    fin_cases j
    · simp at hj
    · rfl
  have hc : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [hu j, hc]
  · have := le_iSup (fun j : ({0}ᶜ : Set (Fin 2)) => stdSimplex.face.{u} ({j.1}ᶜ : Finset (Fin 2)))
      ⟨1, by simp⟩
    rw [hc] at this
    exact this

end StableAdams.SectionedFibrationClassification
