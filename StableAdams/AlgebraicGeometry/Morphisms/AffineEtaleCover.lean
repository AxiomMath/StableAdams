module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A quasi-compact scheme is the image of an étale surjection from an affine scheme

For `X` quasi-compact, finitely many affine opens `Uᵢ = Spec Aᵢ` cover `X`. With `A = ∏ Aᵢ`, the map
`Spec A ≅ ∐ Spec Aᵢ ⟶ X` is étale and surjective (`exists_affine_etale_cover`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

/-- **Quasi-compact schemes have an affine étale surjective cover.** -/
theorem exists_affine_etale_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (A : CommRingCat.{u}) (π : Spec A ⟶ X), Etale π ∧ Surjective π := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ (U : X.affineOpens), (U : Set X) := fun x _ => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U : Set X))
    (fun U => (U : X.Opens).isOpen) hcov
  let R : s → CommRingCat.{u} := fun U => Γ(X, (U.1 : X.Opens))
  let φ : (∐ fun U : s => Spec (R U)) ⟶ X :=
    Sigma.desc fun U => U.1.2.isoSpec.inv ≫ (U.1 : X.Opens).ι
  have hφ : Etale φ :=
    @IsZariskiLocalAtSource.sigmaDesc _ (HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @Etale) (Q := RingHom.Etale)) _ _ _ _ _ fun _ => inferInstance
  refine ⟨CommRingCat.of (∀ U, R U), inv (sigmaSpec R) ≫ φ, inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  let y : (U : X.Opens).toScheme := ⟨x, hxU⟩
  refine ⟨sigmaSpec R (Sigma.ι (fun U : s => Spec (R U)) ⟨U, hU⟩ (U.2.isoSpec.hom y)), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc,
    ← Scheme.Hom.comp_apply, Sigma.ι_desc]
  change ((U.2.isoSpec.hom ≫ U.2.isoSpec.inv) ≫ (U : X.Opens).ι) y = x
  rw [Iso.hom_inv_id, Category.id_comp]
  rfl

end StableAdams.EtaleHomotopyType
