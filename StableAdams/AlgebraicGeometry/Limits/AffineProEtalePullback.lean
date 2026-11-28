module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.AffineProEtale
import StableAdams.AlgebraicGeometry.Limits.CofilteredLimitPullback
import StableAdams.AlgebraicGeometry.Limits.AffineProEtale
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibre products of affine pro-étale schemes

* `isAffineProEtale_iso_comp`: affine pro-étale structures transport along isomorphisms of the
  source.
* **`isAffineProEtale_pullback`**: over an affine base, the fibre product of two affine pro-étale
  schemes is affine pro-étale. It is the limit over `J₁ᵒᵖ × J₂ᵒᵖ` of the affine étale fibre
  products of the stages (`PbLimit.isLimit`), so `isAffineProEtale_of_isLimit` applies.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.EtaleHomotopyType

/-- Affine pro-étale structures transport along isomorphisms of the source. -/
theorem isAffineProEtale_iso_comp {T T' X : Scheme.{u}} {t : T ⟶ X} (ht : IsAffineProEtale t)
    (e : T' ≅ T) : IsAffineProEtale (e.hom ≫ t) := by
  obtain ⟨J, hJ₁, hJ₂, F, τ, e', hτe, hτc, hte⟩ := ht
  exact ⟨J, hJ₁, hJ₂, F, τ, e ≪≫ e', hτe, hτc, fun j => by
    rw [Iso.trans_hom, Category.assoc, hte]⟩

/-- **Fibre products of affine pro-étale schemes over an affine base are affine pro-étale.** -/
theorem isAffineProEtale_pullback {Y T₁ T₂ : Scheme.{u}} [IsAffine Y] {t₁ : T₁ ⟶ Y}
    {t₂ : T₂ ⟶ Y} (h₁ : IsAffineProEtale t₁) (h₂ : IsAffineProEtale t₂) :
    IsAffineProEtale (pullback.fst t₁ t₂ ≫ t₁) := by
  obtain ⟨J₁, hJ₁, hJ₁', F₁, τ₁, e₁, hτe₁, hτc₁, hte₁⟩ := h₁
  obtain ⟨J₂, hJ₂, hJ₂', F₂, τ₂, e₂, hτe₂, hτc₂, hte₂⟩ := h₂
  let := hJ₁; let := hJ₂
  have := hJ₁'; have := hJ₂'
  let D₁ : J₁ᵒᵖ ⥤ Scheme.{u} := F₁.op ⋙ Scheme.Spec
  let D₂ : J₂ᵒᵖ ⥤ Scheme.{u} := F₂.op ⋙ Scheme.Spec
  let σ₁ : D₁ ⟶ (Functor.const J₁ᵒᵖ).obj Y :=
    { app j := τ₁ j.unop
      naturality i j f := by
        change Spec.map (F₁.map f.unop) ≫ τ₁ j.unop = τ₁ i.unop ≫ 𝟙 Y
        rw [hτc₁, Category.comp_id] }
  let σ₂ : D₂ ⟶ (Functor.const J₂ᵒᵖ).obj Y :=
    { app j := τ₂ j.unop
      naturality i j f := by
        change Spec.map (F₂.map f.unop) ≫ τ₂ j.unop = τ₂ i.unop ≫ 𝟙 Y
        rw [hτc₂, Category.comp_id] }
  let c₁ : Cone D₁ := Scheme.Spec.mapCone (colimit.cocone F₁).op
  let c₂ : Cone D₂ := Scheme.Spec.mapCone (colimit.cocone F₂).op
  have hc₁ : IsLimit c₁ := isLimitOfPreserves Scheme.Spec (colimit.isColimit F₁).op
  have hc₂ : IsLimit c₂ := isLimitOfPreserves Scheme.Spec (colimit.isColimit F₂).op
  let y₁ : Spec (colimit F₁) ⟶ Y := e₁.inv ≫ t₁
  let y₂ : Spec (colimit F₂) ⟶ Y := e₂.inv ≫ t₂
  have hy₁ : ∀ j, c₁.π.app j ≫ σ₁.app j = y₁ := fun j => by
    change Spec.map (colimit.ι F₁ j.unop) ≫ τ₁ j.unop = e₁.inv ≫ t₁
    rw [← hte₁ j.unop, Iso.inv_hom_id_assoc]
  have hy₂ : ∀ j, c₂.π.app j ≫ σ₂.app j = y₂ := fun j => by
    change Spec.map (colimit.ι F₂ j.unop) ≫ τ₂ j.unop = e₂.inv ≫ t₂
    rw [← hte₂ j.unop, Iso.inv_hom_id_assoc]
  have hlim := PbLimit.isLimit hy₁ hy₂ hc₁ hc₂
  let τ' : PbLimit.diagram σ₁ σ₂ ⟶ (Functor.const (J₁ᵒᵖ × J₂ᵒᵖ)).obj Y :=
    { app p := PbLimit.pr₁ σ₁ σ₂ p ≫ σ₁.app p.1
      naturality p q f := by
        rw [PbLimit.map_pr₁_assoc, σ₁.naturality]
        rfl }
  have hDa : ∀ p : J₁ᵒᵖ × J₂ᵒᵖ, IsAffine ((PbLimit.diagram σ₁ σ₂).obj p) := fun p => by
    change IsAffine (pullback (τ₁ p.1.unop) (τ₂ p.2.unop)); infer_instance
  have hτ : ∀ p : J₁ᵒᵖ × J₂ᵒᵖ, Etale (τ'.app p) := fun p => by
    have := hτe₁ p.1.unop
    have := hτe₂ p.2.unop
    change Etale (pullback.fst (τ₁ p.1.unop) (τ₂ p.2.unop) ≫ τ₁ p.1.unop)
    infer_instance
  have : IsAffine (PbLimit.cone σ₁ σ₂ hy₁ hy₂).pt := by
    change IsAffine (pullback y₁ y₂)
    infer_instance
  let f : pullback t₁ t₂ ⟶ pullback y₁ y₂ :=
    pullback.map t₁ t₂ y₁ y₂ e₁.hom e₂.hom (𝟙 Y) (by simp [y₁]) (by simp [y₂])
  have hf : f ≫ pullback.fst y₁ y₂ = pullback.fst t₁ t₂ ≫ e₁.hom := pullback.lift_fst _ _ _
  have : IsIso f := by dsimp only [f]; infer_instance
  let e : pullback t₁ t₂ ≅ pullback y₁ y₂ := asIso f
  refine isAffineProEtale_of_isLimit τ' hlim e fun p => ?_
  change f ≫ PbLimit.leg σ₁ σ₂ hy₁ hy₂ p ≫ PbLimit.pr₁ σ₁ σ₂ p ≫ σ₁.app p.1 = _
  rw [PbLimit.leg_pr₁_assoc, hy₁, ← Category.assoc, hf]
  simp [y₁]

end StableAdams.EtaleHomotopyType
