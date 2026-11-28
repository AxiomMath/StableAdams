module

public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Retractions of a neighbourhood onto a subset

* `HasRetract Z N`: `N` retracts onto `Z ⊆ N`;
* **`retract_homeo`**: retractions transport along homeomorphisms.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- `N` retracts onto `Z ⊆ N`. -/
def HasRetract {T : TopCat.{0}} (Z N : Set T) : Prop :=
  ∃ (h : Z ⊆ N) (r : C(N, Z)), ∀ z : Z, r ⟨z.1, h z.2⟩ = z

lemma mem_of_mem_image_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (Ψ : X ≃ₜ Y) {S : Set X}
    {y : Y} (hy : y ∈ Ψ '' S) : Ψ.symm y ∈ S := by
  obtain ⟨u, hu, rfl⟩ := hy
  rwa [Ψ.symm_apply_apply]

/-- **Retractions transport along homeomorphisms.** -/
theorem retract_homeo {T T' : TopCat.{0}} (Ψ : T ≃ₜ T') {Z N : Set T} (hR : HasRetract Z N) :
    HasRetract (Ψ '' Z) (Ψ '' N) := by
  obtain ⟨h, r, hr⟩ := hR
  refine ⟨Set.image_mono h, ⟨fun x => ⟨Ψ (r ⟨Ψ.symm x.1, mem_of_mem_image_homeo Ψ x.2⟩).1,
    Set.mem_image_of_mem Ψ (r _).2⟩, ?_⟩, fun z => ?_⟩
  · refine Continuous.subtype_mk (Ψ.continuous.comp (continuous_subtype_val.comp (r.continuous.comp
      (Continuous.subtype_mk (Ψ.symm.continuous.comp continuous_subtype_val) _)))) _
  · have hz : Ψ.symm z.1 ∈ Z := mem_of_mem_image_homeo Ψ z.2
    have := hr ⟨Ψ.symm z.1, hz⟩
    apply Subtype.ext
    show Ψ (r ⟨Ψ.symm z.1, _⟩).1 = z.1
    rw [this, Ψ.apply_symm_apply]

variable {n : ℕ}

variable {A : Type} [CommRing A] [Algebra ℂ A]

variable {r : ℕ}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
