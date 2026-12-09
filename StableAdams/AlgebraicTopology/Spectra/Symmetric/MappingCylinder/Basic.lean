module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# A generic tensor mapping cylinder

In a monoidal category with pushouts, an object `I` with two points `e₀ e₁ : 𝟙 ⟶ I` gives the
mapping cylinder `gCyl f = (A ⊗ I) ⊔_{A ⊗ 𝟙} B` of `f : A ⟶ B` (glued along `e₁`) and its bottom
inclusion `gIncl f : A ⟶ gCyl f` (at `e₀`).

* `gInclArrowIso`: isomorphic maps have isomorphic cylinder inclusions;
* `gInclWhiskerIso` (braided): `gIncl f ▷ W ≅ gIncl (f ▷ W)` when `- ⊗ W` preserves the defining
  pushout.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.GCyl

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  (I : C) (e₀ e₁ : 𝟙_ C ⟶ I)

omit [MonoidalCategory C] in
/-- An isomorphism of spans induces an isomorphism of the arrows `A ⟶ pushout` through the left
inclusions, given compatible maps into the left corners. -/
noncomputable def pushoutInlArrowIso {X Y Z X' Y' Z' A : C} {f : X ⟶ Y} {g : X ⟶ Z}
    {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} (iX : X ≅ X') (iY : Y ≅ Y') (iZ : Z ≅ Z')
    (wf : iX.hom ≫ f' = f ≫ iY.hom) (wg : iX.hom ≫ g' = g ≫ iZ.hom) {x : A ⟶ pushout f g}
    {x' : A ⟶ pushout f' g'} (a : A ⟶ Y) (a' : A ⟶ Y') (hx : x = a ≫ pushout.inl f g)
    (hx' : x' = a' ≫ pushout.inl f' g') (h : a ≫ iY.hom = a') :
    Arrow.mk x ≅ Arrow.mk x' :=
  Arrow.isoMk (Iso.refl A) (HasColimit.isoOfNatIso (spanExt iX iY iZ wf wg)) (by
    subst hx hx' h
    simp only [Arrow.mk_hom, Iso.refl_hom, Category.assoc]
    erw [HasColimit.isoOfNatIso_ι_hom]
    rw [spanExt_hom_app_left]
    erw [Category.id_comp])

omit [HasPushouts C] in
/-- Right whiskering of an isomorphism of arrows. -/
noncomputable def arrowWhiskerIso {X Y X' Y' : C} {x : X ⟶ Y} {x' : X' ⟶ Y'}
    (e : Arrow.mk x ≅ Arrow.mk x') (W : C) : Arrow.mk (x ▷ W) ≅ Arrow.mk (x' ▷ W) :=
  Arrow.isoMk (whiskerRightIso (Arrow.leftFunc.mapIso e) W)
    (whiskerRightIso (Arrow.rightFunc.mapIso e) W) (by
      change e.hom.left ▷ W ≫ x' ▷ W = x ▷ W ≫ e.hom.right ▷ W
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (· ▷ W) (Arrow.w e.hom))

omit [HasPushouts C] in
/-- Left whiskering of an isomorphism of arrows. -/
noncomputable def arrowWhiskerLeftIso {X Y X' Y' : C} {x : X ⟶ Y} {x' : X' ⟶ Y'}
    (e : Arrow.mk x ≅ Arrow.mk x') (W : C) : Arrow.mk (W ◁ x) ≅ Arrow.mk (W ◁ x') :=
  Arrow.isoMk (whiskerLeftIso W (Arrow.leftFunc.mapIso e))
    (whiskerLeftIso W (Arrow.rightFunc.mapIso e)) (by
      change W ◁ e.hom.left ≫ W ◁ x' = W ◁ x ≫ W ◁ e.hom.right
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (W ◁ ·) (Arrow.w e.hom))

omit [HasPushouts C] in
/-- The braiding as an isomorphism of arrows `W ◁ x ≅ x ▷ W`. -/
noncomputable def braidArrowIso [BraidedCategory C] {X Y : C} (x : X ⟶ Y) (W : C) :
    Arrow.mk (W ◁ x) ≅ Arrow.mk (x ▷ W) :=
  Arrow.isoMk (β_ W X) (β_ W Y) (BraidedCategory.braiding_naturality_right W x).symm

omit [MonoidalCategory C] [HasPushouts C] in
/-- Lifting properties transfer along isomorphisms of arrows given as objects of `Arrow C`. -/
theorem hasLiftingProperty_of_arrowIso {X Y : Arrow C} (e : X ≅ Y) {E B : C} (q : E ⟶ B)
    (h : HasLiftingProperty Y.hom q) : HasLiftingProperty X.hom q :=
  (HasLiftingProperty.iff_of_arrow_iso_left e q).2 h

/-- The generic tensor mapping cylinder `(A ⊗ I) ⊔_{A ⊗ 𝟙} B`, glued along `e₁`. -/
noncomputable abbrev gCyl {A B : C} (f : A ⟶ B) : C :=
  pushout (A ◁ e₁) ((ρ_ A).hom ≫ f)

/-- The bottom inclusion `A ⟶ gCyl f` at `e₀`. -/
noncomputable def gIncl {A B : C} (f : A ⟶ B) : A ⟶ gCyl I e₁ f :=
  (ρ_ A).inv ≫ A ◁ e₀ ≫ pushout.inl _ _

/-- **Isomorphic maps have isomorphic cylinder inclusions.** -/
noncomputable def gInclArrowIso {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B') (eA : A ≅ A')
    (eB : B ≅ B') (w : f ≫ eB.hom = eA.hom ≫ f') :
    Arrow.mk (gIncl I e₀ e₁ f) ≅ Arrow.mk (gIncl I e₀ e₁ f') :=
  Arrow.isoMk eA
    (HasColimit.isoOfNatIso (spanExt (whiskerRightIso eA (𝟙_ C)) (whiskerRightIso eA I) eB
      (by rw [whiskerRightIso_hom, whiskerRightIso_hom]; exact (whisker_exchange eA.hom e₁).symm)
      (by
        rw [whiskerRightIso_hom, Category.assoc, w, ← Category.assoc, ← Category.assoc,
          rightUnitor_naturality])))
    (by
      simp only [gIncl, Arrow.mk_hom, Category.assoc]
      erw [HasColimit.isoOfNatIso_ι_hom]
      simp only [spanExt_hom_app_left, whiskerRightIso_hom]
      rw [whisker_exchange_assoc]
      erw [← rightUnitor_inv_naturality_assoc])

section Whisker

variable [BraidedCategory C]

/-- The swap `(A ⊗ X) ⊗ W ≅ (A ⊗ W) ⊗ X`. -/
noncomputable def swapIso (A X W : C) : (A ⊗ X) ⊗ W ≅ (A ⊗ W) ⊗ X :=
  α_ A X W ≪≫ whiskerLeftIso A (β_ X W) ≪≫ (α_ A W X).symm

omit [HasPushouts C] in
@[reassoc]
lemma swapIso_natural (A W : C) {X Y : C} (g : X ⟶ Y) :
    (A ◁ g) ▷ W ≫ (swapIso A Y W).hom = (swapIso A X W).hom ≫ (A ⊗ W) ◁ g := by
  simp only [swapIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right]
  simp only [Category.assoc]

omit [HasPushouts C] in
lemma swapIso_unit (A W : C) :
    (swapIso A (𝟙_ C) W).hom ≫ (ρ_ (A ⊗ W)).hom = (ρ_ A).hom ▷ W := by
  simp only [swapIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    braiding_tensorUnit_left, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_tensor_hom, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, triangle]

variable {I e₀ e₁}

/-- **Right whiskering commutes with the cylinder**: `gIncl f ▷ W ≅ gIncl (f ▷ W)`. -/
noncomputable def gInclWhiskerIso {A B : C} (f : A ⟶ B) (W : C)
    [PreservesColimit (span (A ◁ e₁) ((ρ_ A).hom ≫ f)) (tensorRight W)] :
    Arrow.mk (gIncl I e₀ e₁ f ▷ W) ≅ Arrow.mk (gIncl I e₀ e₁ (f ▷ W)) :=
  Arrow.isoMk (Iso.refl _)
    (((tensorRight W).map_isPushout (IsPushout.of_hasPushout (A ◁ e₁) ((ρ_ A).hom ≫ f))).isoPushout ≪≫
      HasColimit.isoOfNatIso (spanExt (swapIso A (𝟙_ C) W) (swapIso A I W) (Iso.refl _)
        (swapIso_natural A W e₁).symm
        (by
          rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, swapIso_unit]
          exact (comp_whiskerRight _ _ _).symm)))
    (by
      simp only [gIncl, Arrow.mk_hom, Iso.refl_hom, Category.id_comp, Iso.trans_hom,
        comp_whiskerRight, Category.assoc]
      erw [IsPushout.inl_isoPushout_hom_assoc]
      erw [HasColimit.isoOfNatIso_ι_hom]
      simp only [spanExt_hom_app_left]
      have hu : (ρ_ A).inv ▷ W ≫ (swapIso A (𝟙_ C) W).hom = (ρ_ (A ⊗ W)).inv := by
        rw [← cancel_mono (ρ_ (A ⊗ W)).hom, Category.assoc, swapIso_unit, ← comp_whiskerRight,
          Iso.inv_hom_id, id_whiskerRight, Iso.inv_hom_id]
      rw [swapIso_natural_assoc, ← Category.assoc ((ρ_ A).inv ▷ W), hu])

end Whisker

end StableAdams.ConnectiveComplexKTheory.SymStab.GCyl
