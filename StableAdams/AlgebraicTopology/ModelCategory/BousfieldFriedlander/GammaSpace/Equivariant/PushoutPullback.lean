module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.CoskeletalFiltration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClass
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushouts and pullbacks of pointed `G`-objects, computed underlying

`actPushout f g` and `actPullback f g` are the pushout/pullback of the underlying pointed
simplicial sets with the induced actions (the same construction as Phase 1's `relLatchSrcρ`,
`relMatchTgtρ`), with their structure maps and universal maps as equivariant maps. We also record
that the classes of the pointed group model are invariant under isomorphisms of arrows.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PointedSimplicialSetModel.PointedModel

variable {G : Type} [Group G]

section Pushout

variable {X Y₁ Y₂ : Action PtSSet.{u} G} (f : X ⟶ Y₁) (g : X ⟶ Y₂)

/-- The induced action on the pushout. -/
noncomputable def poρ (σ : G) : pushout f.hom g.hom ⟶ pushout f.hom g.hom :=
  pushout.map f.hom g.hom f.hom g.hom (Y₁.ρ σ).asHom (Y₂.ρ σ).asHom (X.ρ σ).asHom
    (f.comm σ).symm (g.comm σ).symm

/-- The pushout of pointed `G`-objects. -/
noncomputable abbrev actPushout : Action PtSSet.{u} G where
  V := pushout f.hom g.hom
  ρ := { toFun := fun σ => .of (poρ f g σ)
         map_one' := End.ext <| by
           apply pushout.hom_ext
           · simp only [poρ, pushout.inl_desc, map_one, End.one_asHom, Category.comp_id]
             exact Category.id_comp _
           · simp only [poρ, pushout.inr_desc, map_one, End.one_asHom, Category.comp_id]
             exact Category.id_comp _
         map_mul' := fun σ τ => End.ext <| by
           apply pushout.hom_ext
           · simp only [poρ, pushout.inl_desc, pushout.inl_desc_assoc, map_mul, End.mul_asHom,
               Category.assoc]
           · simp only [poρ, pushout.inr_desc, pushout.inr_desc_assoc, map_mul, End.mul_asHom,
               Category.assoc] }

/-- The first structure map. -/
noncomputable abbrev aInl : Y₁ ⟶ actPushout f g where
  hom := pushout.inl f.hom g.hom
  comm σ := by
    change (Y₁.ρ σ).asHom ≫ pushout.inl _ _ = pushout.inl _ _ ≫ poρ f g σ
    simp only [poρ, pushout.inl_desc]

/-- The second structure map. -/
noncomputable abbrev aInr : Y₂ ⟶ actPushout f g where
  hom := pushout.inr f.hom g.hom
  comm σ := by
    change (Y₂.ρ σ).asHom ≫ pushout.inr _ _ = pushout.inr _ _ ≫ poρ f g σ
    simp only [poρ, pushout.inr_desc]

lemma aInl_comm : f ≫ aInl f g = g ≫ aInr f g := Action.Hom.ext pushout.condition

/-- The universal map out of the pushout. -/
noncomputable abbrev aDesc {W : Action PtSSet.{u} G} (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    (w : f ≫ h₁ = g ≫ h₂) : actPushout f g ⟶ W where
  hom := pushout.desc h₁.hom h₂.hom (by rw [← Action.comp_hom, ← Action.comp_hom, w])
  comm σ := by
    change poρ f g σ ≫ _ = _ ≫ (W.ρ σ).asHom
    apply pushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc]
      erw [pushout.inl_desc, Category.assoc, pushout.inl_desc]
      exact h₁.comm σ
    · rw [← Category.assoc, ← Category.assoc]
      erw [pushout.inr_desc, Category.assoc, pushout.inr_desc]
      exact h₂.comm σ

@[reassoc (attr := simp)]
lemma aInl_desc {W : Action PtSSet.{u} G} (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W) (w : f ≫ h₁ = g ≫ h₂) :
    aInl f g ≫ aDesc f g h₁ h₂ w = h₁ := Action.Hom.ext (pushout.inl_desc _ _ _)

@[reassoc (attr := simp)]
lemma aInr_desc {W : Action PtSSet.{u} G} (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W) (w : f ≫ h₁ = g ≫ h₂) :
    aInr f g ≫ aDesc f g h₁ h₂ w = h₂ := Action.Hom.ext (pushout.inr_desc _ _ _)

lemma aDesc_hom_ext {W : Action PtSSet.{u} G} {φ ψ : actPushout f g ⟶ W}
    (h₁ : aInl f g ≫ φ = aInl f g ≫ ψ) (h₂ : aInr f g ≫ φ = aInr f g ≫ ψ) : φ = ψ :=
  Action.Hom.ext (pushout.hom_ext (congrArg Action.Hom.hom h₁) (congrArg Action.Hom.hom h₂))

end Pushout

section Pullback

variable {X₁ X₂ Y : Action PtSSet.{u} G} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

/-- The induced action on the pullback. -/
noncomputable def pbρ (σ : G) : pullback f.hom g.hom ⟶ pullback f.hom g.hom :=
  pullback.map f.hom g.hom f.hom g.hom (X₁.ρ σ).asHom (X₂.ρ σ).asHom (Y.ρ σ).asHom
    (f.comm σ).symm (g.comm σ).symm

/-- The pullback of pointed `G`-objects. -/
noncomputable abbrev actPullback : Action PtSSet.{u} G where
  V := pullback f.hom g.hom
  ρ := { toFun := fun σ => .of (pbρ f g σ)
         map_one' := End.ext <| by
           apply pullback.hom_ext
           · simp only [pbρ, pullback.lift_fst, map_one, End.one_asHom, Category.id_comp]
             exact (Category.comp_id _).symm
           · simp only [pbρ, pullback.lift_snd, map_one, End.one_asHom, Category.id_comp]
             exact (Category.comp_id _).symm
         map_mul' := fun σ τ => End.ext <| by
           apply pullback.hom_ext
           · simp only [pbρ, pullback.lift_fst, pullback.lift_fst_assoc, map_mul, End.mul_asHom,
               Category.assoc]
           · simp only [pbρ, pullback.lift_snd, pullback.lift_snd_assoc, map_mul, End.mul_asHom,
               Category.assoc] }

/-- The first projection. -/
noncomputable abbrev aFst : actPullback f g ⟶ X₁ where
  hom := pullback.fst f.hom g.hom
  comm σ := by
    change pbρ f g σ ≫ pullback.fst _ _ = _
    simp only [pbρ, pullback.lift_fst]

/-- The second projection. -/
noncomputable abbrev aSnd : actPullback f g ⟶ X₂ where
  hom := pullback.snd f.hom g.hom
  comm σ := by
    change pbρ f g σ ≫ pullback.snd _ _ = _
    simp only [pbρ, pullback.lift_snd]

/-- The universal map into the pullback. -/
noncomputable abbrev aLift {W : Action PtSSet.{u} G} (h₁ : W ⟶ X₁) (h₂ : W ⟶ X₂)
    (w : h₁ ≫ f = h₂ ≫ g) : W ⟶ actPullback f g where
  hom := pullback.lift h₁.hom h₂.hom (by rw [← Action.comp_hom, ← Action.comp_hom, w])
  comm σ := by
    change _ ≫ _ = _ ≫ pbρ f g σ
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      erw [pullback.lift_fst]
      erw [pullback.lift_fst]
      erw [pullback.lift_fst_assoc]
      exact h₁.comm σ
    · rw [Category.assoc, Category.assoc]
      erw [pullback.lift_snd]
      erw [pullback.lift_snd]
      erw [pullback.lift_snd_assoc]
      exact h₂.comm σ

@[reassoc (attr := simp)]
lemma aLift_fst {W : Action PtSSet.{u} G} (h₁ : W ⟶ X₁) (h₂ : W ⟶ X₂) (w : h₁ ≫ f = h₂ ≫ g) :
    aLift f g h₁ h₂ w ≫ aFst f g = h₁ := Action.Hom.ext (pullback.lift_fst _ _ _)

@[reassoc (attr := simp)]
lemma aLift_snd {W : Action PtSSet.{u} G} (h₁ : W ⟶ X₁) (h₂ : W ⟶ X₂) (w : h₁ ≫ f = h₂ ≫ g) :
    aLift f g h₁ h₂ w ≫ aSnd f g = h₂ := Action.Hom.ext (pullback.lift_snd _ _ _)

lemma aFst_comm : aFst f g ≫ f = aSnd f g ≫ g := Action.Hom.ext pullback.condition

lemma aLift_hom_ext {W : Action PtSSet.{u} G} {φ ψ : W ⟶ actPullback f g}
    (h₁ : φ ≫ aFst f g = ψ ≫ aFst f g) (h₂ : φ ≫ aSnd f g = ψ ≫ aSnd f g) : φ = ψ :=
  Action.Hom.ext (pullback.hom_ext (congrArg Action.Hom.hom h₁) (congrArg Action.Hom.hom h₂))

end Pullback

/-! ### Invariance of the group-model classes under isomorphisms of arrows -/

section Invariance

variable {X Y X' Y' : Action PtSSet.{u} G} {i : X ⟶ Y} {i' : X' ⟶ Y'}
  (e : CategoryTheory.Arrow.mk i ≅ CategoryTheory.Arrow.mk i')

include e in
lemma isPtGCof_of_arrowIso (h : IsPtGCof Y i.hom) : IsPtGCof Y' i'.hom := by
  have hw : i' = e.inv.left ≫ i ≫ e.hom.right := by
    have h0 := CategoryTheory.Arrow.w e.hom
    calc i' = (e.inv.left ≫ e.hom.left) ≫ i' := by
          rw [← CategoryTheory.Arrow.comp_left, e.inv_hom_id, CategoryTheory.Arrow.id_left,
            Category.id_comp]
      _ = e.inv.left ≫ i ≫ e.hom.right := by rw [Category.assoc]; exact congrArg _ h0
  have hi1 : IsIso e.inv.left.hom := ⟨⟨e.hom.left.hom,
    congrArg Action.Hom.hom (congrArg CategoryTheory.Arrow.Hom.left e.inv_hom_id),
    congrArg Action.Hom.hom (congrArg CategoryTheory.Arrow.Hom.left e.hom_inv_id)⟩⟩
  have hi2 : IsIso e.hom.right.hom := ⟨⟨e.inv.right.hom,
    congrArg Action.Hom.hom (congrArg CategoryTheory.Arrow.Hom.right e.hom_inv_id),
    congrArg Action.Hom.hom (congrArg CategoryTheory.Arrow.Hom.right e.inv_hom_id)⟩⟩
  have := h.1
  refine ⟨by rw [hw, Action.comp_hom, Action.comp_hom]; infer_instance, fun K y hy σ hσ => ?_⟩
  set y₀ := (e.inv.right.hom.app K).toFun y
  refine h.2 K y₀ ?_ σ ?_
  · rintro ⟨x, hx⟩
    apply hy
    refine ⟨(e.hom.left.hom.app K).toFun x, ?_⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Action.Hom.hom
      (CategoryTheory.Arrow.w e.hom)) K) x
    have h2 : (e.hom.right.hom.app K).toFun y₀ = y := by
      change ((e.inv ≫ e.hom).right.hom.app K).toFun y = y
      rw [e.inv_hom_id]; rfl
    change (i'.hom.app K).toFun ((e.hom.left.hom.app K).toFun x) = y
    rw [← h2, ← hx]
    exact h1
  · have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app (e.inv.right.comm σ) K) y
    change ((e.inv.right.hom.app K).toFun (((Y'.ρ σ).asHom.app K).toFun y)) =
      (((Y.ρ σ).asHom.app K).toFun ((e.inv.right.hom.app K).toFun y)) at h3
    rw [← h3, hσ]

/-- The underlying arrow isomorphism. -/
noncomputable def underArrowIso : CategoryTheory.Arrow.mk i.hom ≅ CategoryTheory.Arrow.mk i'.hom :=
  CategoryTheory.Arrow.isoMk ((Action.forget _ _).mapIso (CategoryTheory.Arrow.leftFunc.mapIso e))
    ((Action.forget _ _).mapIso (CategoryTheory.Arrow.rightFunc.mapIso e))
    (congrArg Action.Hom.hom (CategoryTheory.Arrow.w e.hom))

include e in
lemma weP_of_actArrowIso (h : weP i.hom) : weP i'.hom := weP_of_arrowIso (underArrowIso e) h

include e in
lemma fibP_of_actArrowIso (h : fibP i.hom) : fibP i'.hom := by
  rw [fibP_eq_rlp] at h ⊢
  have : tcofP.{u}.rlp.RespectsIso := rlp_respectsIso _
  exact (tcofP.{u}.rlp.arrow_mk_iso_iff (underArrowIso e)).1 h

include e in
lemma tfibP_of_actArrowIso (h : tfibP i.hom) : tfibP i'.hom := by
  rw [tfibP_iff] at h ⊢
  exact ⟨fibP_of_actArrowIso e h.1, weP_of_actArrowIso e h.2⟩

end Invariance

end StableAdams.SectionedFibrationClassification.BFGamma
