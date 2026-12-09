module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Schemes whose pairs of points lie in affine opens are separated

If every two points of `X` lie in a common affine open, then `X` is separated
(Hübner–Schmidt, Remark 7.15, citing Stacks 01KP for the finite-subset version). The diagonal
`X ⟶ X ⨯ X` is a closed immersion locally on the target: over `pr₁⁻¹ W ∩ pr₂⁻¹ W`, for `W` an
affine open, it is identified with the diagonal of `W` followed by a monomorphism.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {X : Scheme.{u}}

/-- The open `pr₁⁻¹ W ∩ pr₂⁻¹ W` of `X ⨯ X`. -/
abbrev sqOpen (W : X.Opens) : (X ⨯ X).Opens :=
  ((prod.fst : X ⨯ X ⟶ X) ⁻¹ᵁ W) ⊓ ((prod.snd : X ⨯ X ⟶ X) ⁻¹ᵁ W)

lemma diag_preimage_sqOpen (W : X.Opens) : prod.lift (𝟙 X) (𝟙 X) ⁻¹ᵁ sqOpen W = W := by
  ext x
  change ((prod.lift (𝟙 X) (𝟙 X) ≫ prod.fst) x ∈ W ∧ (prod.lift (𝟙 X) (𝟙 X) ≫ prod.snd) x ∈ W) ↔ _
  simp

/-- The comparison `pr₁⁻¹ W ∩ pr₂⁻¹ W ⟶ W ⨯ W`. -/
def sqLift (W : X.Opens) : (sqOpen W).toScheme ⟶ W.toScheme ⨯ W.toScheme :=
  prod.lift
    (IsOpenImmersion.lift W.ι ((sqOpen W).ι ≫ prod.fst) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact z.2.1))
    (IsOpenImmersion.lift W.ι ((sqOpen W).ι ≫ prod.snd) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact z.2.2))

lemma sqLift_map (W : X.Opens) : sqLift W ≫ prod.map W.ι W.ι = (sqOpen W).ι := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.map_fst, sqLift, prod.lift_fst_assoc, IsOpenImmersion.lift_fac]
  · rw [Category.assoc, prod.map_snd, sqLift, prod.lift_snd_assoc, IsOpenImmersion.lift_fac]

instance (W : X.Opens) : Mono (sqLift W) :=
  mono_of_mono_fac (sqLift_map W)

lemma diag_restrict_sqLift (W : X.Opens) :
    prod.lift (𝟙 X) (𝟙 X) ∣_ sqOpen W ≫ sqLift W =
      (X.isoOfEq (diag_preimage_sqOpen W)).hom ≫ prod.lift (𝟙 W.toScheme) (𝟙 W.toScheme) := by
  apply prod.hom_ext
  · rw [← cancel_mono W.ι, Category.assoc, Category.assoc, sqLift, prod.lift_fst_assoc,
      IsOpenImmersion.lift_fac, morphismRestrict_ι_assoc, prod.lift_fst, Category.comp_id]
    simp
  · rw [← cancel_mono W.ι, Category.assoc, Category.assoc, sqLift, prod.lift_snd_assoc,
      IsOpenImmersion.lift_fac, morphismRestrict_ι_assoc, prod.lift_snd, Category.comp_id]
    simp

lemma closedImm_restrict (W : X.Opens) (hW : IsAffineOpen W) :
    IsClosedImmersion (prod.lift (𝟙 X) (𝟙 X) ∣_ sqOpen W) := by
  have : IsAffine W.toScheme := hW
  have h₁ : IsClosedImmersion (prod.lift (𝟙 W.toScheme) (𝟙 W.toScheme)) := inferInstance
  have h₂ : IsClosedImmersion ((X.isoOfEq (diag_preimage_sqOpen W)).hom ≫
      prod.lift (𝟙 W.toScheme) (𝟙 W.toScheme)) := inferInstance
  have : IsClosedImmersion (prod.lift (𝟙 X) (𝟙 X) ∣_ sqOpen W ≫ sqLift W) := by
    rw [diag_restrict_sqLift]; exact h₂
  exact IsClosedImmersion.of_comp _ (sqLift W)

/-- **If every two points lie in a common affine open, `X` is separated.** -/
theorem isSeparated_of_pairs
    (hX : ∀ x y : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ y ∈ W) : X.IsSeparated := by
  rw [Scheme.isSeparated_iff_isClosedImmersion_prod_lift]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun W : X.affineOpens => sqOpen (W : X.Opens)) ?_ fun W => ?_
  · refine top_unique fun z _ => ?_
    obtain ⟨W, hW, h₁, h₂⟩ := hX ((prod.fst : X ⨯ X ⟶ X) z) ((prod.snd : X ⨯ X ⟶ X) z)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW⟩, h₁, h₂⟩
  · exact closedImm_restrict (W : X.Opens) W.2

end StableAdams.EtaleHomotopyType
