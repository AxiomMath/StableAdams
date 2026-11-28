module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.ExistsUniqueHom
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homeomorphisms of finite étale covers are algebraic isomorphisms

Over an affine base `Z` of finite type over `ℂ`, let `g₁ : W₁ ⟶ Z` and `g₂ : W₂ ⟶ Z` be finite étale.

* **`existsUnique_iso_of_homeomorph`**: every homeomorphism `σ : Pt W₁ ≃ₜ Pt W₂` over `Pt Z` is the point
  map of a unique isomorphism `u : W₁ ≅ W₂` over `Z`.

  The proof applies unconditional full faithfulness (`existsUnique_overHom_of_continuous_affine`) to `σ`
  and to `σ⁻¹`. Uniqueness of the identity lift then gives both inverse laws.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {Z W₁ W₂ : Over SpecC} [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
  (g₁ : W₁ ⟶ Z) (g₂ : W₂ ⟶ Z) [IsFinite g₁.left] [Etale g₁.left] [IsFinite g₂.left] [Etale g₂.left]

/-- The identity is the only endomorphism over `Z` acting as the identity on points. -/
lemma eq_id_of_ptFunctor_map {u : W₁ ⟶ W₁} (hu : u ≫ g₁ = g₁) (hpt : ∀ a, ptFunctor.map u a = a) :
    u = 𝟙 W₁ := by
  obtain ⟨_, -, huniq⟩ := existsUnique_overHom_of_continuous_affine g₁ g₁ id continuous_id fun _ => rfl
  exact (huniq u ⟨hu, hpt⟩).trans (huniq (𝟙 W₁) ⟨Category.id_comp _, fun a => by simp⟩).symm

/-- **Homeomorphisms over `Pt Z` of finite étale covers lift uniquely to isomorphisms over `Z`.** -/
theorem existsUnique_iso_of_homeomorph (σ : ptFunctor.obj W₁ ≃ₜ ptFunctor.obj W₂)
    (hσ : ∀ a, ptFunctor.map g₂ (σ a) = ptFunctor.map g₁ a) :
    ∃! u : W₁ ≅ W₂, u.hom ≫ g₂ = g₁ ∧ ∀ a, ptFunctor.map u.hom a = σ a := by
  obtain ⟨u, ⟨hu, hupt⟩, huniq⟩ :=
    existsUnique_overHom_of_continuous_affine g₁ g₂ σ σ.continuous hσ
  obtain ⟨v, ⟨hv, hvpt⟩, -⟩ := existsUnique_overHom_of_continuous_affine g₂ g₁ σ.symm σ.symm.continuous
    fun b => by rw [← hσ, Homeomorph.apply_symm_apply]
  have huv : u ≫ v = 𝟙 W₁ := eq_id_of_ptFunctor_map g₁ (by rw [Category.assoc, hv, hu]) fun a => by
    rw [Functor.map_comp, TopCat.comp_app, hupt, hvpt, Homeomorph.symm_apply_apply]
  have hvu : v ≫ u = 𝟙 W₂ := eq_id_of_ptFunctor_map g₂ (by rw [Category.assoc, hu, hv]) fun b => by
    rw [Functor.map_comp, TopCat.comp_app, hvpt, hupt, Homeomorph.apply_symm_apply]
  refine ⟨⟨u, v, huv, hvu⟩, ⟨hu, hupt⟩, fun u' hu' => ?_⟩
  exact Iso.ext (huniq u'.hom hu')

end Artin

end StableAdams.EtaleHomotopyType
