module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Limits and colimits of module objects (generic support)
-/

universe w w' v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace StableAdams.SectionedFibrationClassification.SymSp.ModLim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The action of a module, in self-action notation. -/
abbrev sm (X : C) [ModObj A X] : A ⊗ X ⟶ X := ModObj.smul (M := A) (X := X)

lemma one_sm (X : C) [ModObj A X] : η ▷ X ≫ sm A X = (λ_ X).hom := by
  have h := ModObj.one_smul (M := A) X
  simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] using h

lemma mul_sm (X : C) [ModObj A X] :
    μ ▷ X ≫ sm A X = (α_ A A X).hom ≫ A ◁ sm A X ≫ sm A X := by
  have h := ModObj.mul_smul (M := A) X
  simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso,
    selfLeftAction_actionHomRight] using h

lemma hom_sm {X Y : Mod C A} (f : X ⟶ Y) : sm A X.X ≫ f.hom = A ◁ f.hom ≫ sm A Y.X :=
  f.isModHom.smul_hom

/-- Build a module map from an equation in self-action notation. -/
def homMk {X Y : Mod C A} (f : X.X ⟶ Y.X) (h : sm A X.X ≫ f = A ◁ f ≫ sm A Y.X) : X ⟶ Y :=
  Mod.Hom.mk' f h

@[simp] lemma homMk_hom {X Y : Mod C A} (f : X.X ⟶ Y.X) (h) : (homMk A f h : X ⟶ Y).hom = f :=
  rfl

instance : (Mod.forget (D := C) A).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    change IsIso f.hom at hf
    refine ⟨homMk A (inv f.hom) ?_, Mod.hom_ext _ _ (IsIso.hom_inv_id f.hom),
      Mod.hom_ext _ _ (IsIso.inv_hom_id f.hom)⟩
    rw [← cancel_mono f.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, hom_sm A f, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {J : Type w} [Category.{w'} J]

section limits

variable {A} {K : J ⥤ Mod C A} {c : Cone (K ⋙ Mod.forget A)} (hc : IsLimit c)

variable (c) in
/-- The limit projections with module-typed targets. -/
def pr (j : J) : c.pt ⟶ (K.obj j).X := c.π.app j

lemma pr_w {j j' : J} (f : j ⟶ j') : pr c j ≫ (K.map f).hom = pr c j' := c.w f

/-- The cone `A ⊗ c.pt ⟶ K_j`, `A ◁ π_j ≫ γ_j`. -/
def actCone : Cone (K ⋙ Mod.forget A) where
  pt := A ⊗ c.pt
  π :=
    { app j := A ◁ pr c j ≫ sm A (K.obj j).X
      naturality j j' f := by
        have h2 := hom_sm A (K.map f)
        change 𝟙 _ ≫ A ◁ pr c j' ≫ sm A (K.obj j').X =
          (A ◁ pr c j ≫ sm A (K.obj j).X) ≫ (K.map f).hom
        rw [Category.id_comp, Category.assoc, h2, ← MonoidalCategory.whiskerLeft_comp_assoc,
          pr_w] }

/-- The lifted action map on a limit. -/
def limSmul : A ⊗ c.pt ⟶ c.pt := hc.lift (actCone (c := c))

lemma limSmul_π (j : J) :
    limSmul hc ≫ pr c j = A ◁ pr c j ≫ sm A (K.obj j).X :=
  hc.fac actCone j

/-- The lifted action on a limit. -/
@[instance_reducible]
def limModObj : ModObj A c.pt where
  smul := limSmul hc
  one_smul := by
    change η ▷ c.pt ≫ limSmul hc = (λ_ c.pt).hom
    refine hc.hom_ext fun j => ?_
    change _ ≫ pr c j = _ ≫ pr c j
    rw [Category.assoc, limSmul_π, ← whisker_exchange_assoc, one_sm, leftUnitor_naturality]
  mul_smul := by
    change μ ▷ c.pt ≫ limSmul hc = (α_ A A c.pt).hom ≫ A ◁ limSmul hc ≫ limSmul hc
    refine hc.hom_ext fun j => ?_
    change _ ≫ pr c j = _ ≫ pr c j
    rw [Category.assoc, limSmul_π, Category.assoc, Category.assoc, limSmul_π,
      ← MonoidalCategory.whiskerLeft_comp_assoc, limSmul_π, ← whisker_exchange_assoc, mul_sm,
      associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The lifted module on the limit point. -/
def limMod : Mod C A :=
  letI := limModObj hc
  ⟨c.pt⟩

lemma limMod_sm_π (j : J) :
    sm A (limMod hc).X ≫ pr c j = A ◁ pr c j ≫ sm A (K.obj j).X :=
  limSmul_π hc j

/-- The lifted cone of modules. -/
def limCone : Cone K where
  pt := limMod hc
  π :=
    { app j := homMk A (pr c j) (limMod_sm_π hc j)
      naturality j j' f := by
        apply Mod.hom_ext
        exact (Category.id_comp _).trans (c.w f).symm }

/-- The underlying lift. -/
def liftL (s : Cone K) : s.pt.X ⟶ c.pt := hc.lift ((Mod.forget A).mapCone s)

lemma liftL_pr (s : Cone K) (j : J) : liftL hc s ≫ pr c j = (s.π.app j).hom := hc.fac _ j

/-- The lifted cone is a limit. -/
def limConeIsLimit : IsLimit (limCone hc) where
  lift s := homMk A (liftL hc s) (by
    refine hc.hom_ext fun j => ?_
    have e1 : (sm A s.pt.X ≫ liftL hc s) ≫ pr c j = A ◁ (s.π.app j).hom ≫ sm A (K.obj j).X := by
      rw [Category.assoc, liftL_pr]; exact hom_sm A (s.π.app j)
    have e2 : (A ◁ liftL hc s ≫ limSmul hc) ≫ pr c j =
        A ◁ (s.π.app j).hom ≫ sm A (K.obj j).X := by
      rw [Category.assoc, limSmul_π, ← MonoidalCategory.whiskerLeft_comp_assoc, liftL_pr]
    exact e1.trans e2.symm)
  fac s j := Mod.hom_ext _ _ (hc.fac _ j)
  uniq s m hm := Mod.hom_ext _ _ (hc.uniq ((Mod.forget A).mapCone s) m.hom fun j =>
    congrArg Mod.Hom.hom (hm j))

end limits

/-- The forgetful functor creates all limits. -/
noncomputable instance createsLimitsOfSize : CreatesLimitsOfSize.{w, w'} (Mod.forget (D := C) A) where
  CreatesLimitsOfShape {J _} :=
    { CreatesLimit {K} := createsLimitOfReflectsIso fun c hc =>
        { liftedCone := limCone hc
          validLift := Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm)
          makesLimit := limConeIsLimit hc } }

section colimits

variable {A} [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
variable {K : J ⥤ Mod C A} {c : Cocone (K ⋙ Mod.forget A)} (hc : IsColimit c)

variable (c) in
/-- The colimit injections with module-typed sources. -/
def inj (j : J) : (K.obj j).X ⟶ c.pt := c.ι.app j

omit [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)] in
lemma inj_w {j j' : J} (f : j ⟶ j') : (K.map f).hom ≫ inj c j' = inj c j := c.w f

/-- The cocone `A ⊗ K_j ⟶ c.pt`, `γ_j ≫ ι_j`. -/
def actCocone : Cocone (K ⋙ Mod.forget A ⋙ tensorLeft A) where
  pt := c.pt
  ι :=
    { app j := sm A (K.obj j).X ≫ inj c j
      naturality j j' f := by
        have h2 := hom_sm A (K.map f)
        change A ◁ (K.map f).hom ≫ sm A (K.obj j').X ≫ inj c j' =
          (sm A (K.obj j).X ≫ inj c j) ≫ 𝟙 _
        rw [Category.comp_id, ← reassoc_of% h2, inj_w] }

/-- `X ⊗ -` applied to the colimit cocone. -/
noncomputable def tensorColim (X : C) : IsColimit ((tensorLeft X).mapCocone c) :=
  isColimitOfPreserves (tensorLeft X) hc

include hc in
lemma tensorColim_hom_ext (X : C) {T : C} {f g : X ⊗ c.pt ⟶ T}
    (h : ∀ j, X ◁ inj c j ≫ f = X ◁ inj c j ≫ g) : f = g :=
  (tensorColim hc X).hom_ext h

/-- The lifted action map on a colimit. -/
noncomputable def colimSmul : A ⊗ c.pt ⟶ c.pt := (tensorColim hc A).desc (actCocone (c := c))

lemma ι_colimSmul (j : J) :
    A ◁ inj c j ≫ colimSmul hc = sm A (K.obj j).X ≫ inj c j :=
  (tensorColim hc A).fac actCocone j

/-- The lifted action on a colimit. -/
@[instance_reducible]
noncomputable def colimModObj : ModObj A c.pt where
  smul := colimSmul hc
  one_smul := by
    change η ▷ c.pt ≫ colimSmul hc = (λ_ c.pt).hom
    refine tensorColim_hom_ext hc (𝟙_ C) fun j => ?_
    rw [whisker_exchange_assoc, ι_colimSmul, reassoc_of% (one_sm A (K.obj j).X),
      leftUnitor_naturality]
  mul_smul := by
    change μ ▷ c.pt ≫ colimSmul hc = (α_ A A c.pt).hom ≫ A ◁ colimSmul hc ≫ colimSmul hc
    refine tensorColim_hom_ext hc (A ⊗ A) fun j => ?_
    rw [whisker_exchange_assoc, ι_colimSmul, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ι_colimSmul,
      MonoidalCategory.whiskerLeft_comp_assoc, ι_colimSmul, reassoc_of% (mul_sm A (K.obj j).X)]

/-- The lifted module on the colimit point. -/
noncomputable def colimMod : Mod C A :=
  letI := colimModObj hc
  ⟨c.pt⟩

lemma ι_colimMod_sm (j : J) :
    A ◁ inj c j ≫ sm A (colimMod hc).X = sm A (K.obj j).X ≫ inj c j :=
  ι_colimSmul hc j

/-- The lifted cocone of modules. -/
noncomputable def colimCocone : Cocone K where
  pt := colimMod hc
  ι :=
    { app j := homMk A (inj c j) (ι_colimMod_sm hc j).symm
      naturality j j' f := by
        apply Mod.hom_ext
        exact (c.w f).trans (Category.comp_id _).symm }

/-- The underlying descent. -/
noncomputable def descL (s : Cocone K) : c.pt ⟶ s.pt.X :=
  hc.desc ((Mod.forget A).mapCocone s)

lemma inj_descL (s : Cocone K) (j : J) : inj c j ≫ descL hc s = (s.ι.app j).hom := hc.fac _ j

/-- The lifted cocone is a colimit. -/
noncomputable def colimCoconeIsColimit : IsColimit (colimCocone hc) where
  desc s := homMk A (descL hc s) (by
    refine tensorColim_hom_ext hc A fun j => ?_
    have e1 : A ◁ inj c j ≫ colimSmul hc ≫ descL hc s = sm A (K.obj j).X ≫ (s.ι.app j).hom := by
      rw [reassoc_of% (ι_colimSmul hc j), inj_descL]
    have e2 : A ◁ inj c j ≫ A ◁ descL hc s ≫ sm A s.pt.X = sm A (K.obj j).X ≫ (s.ι.app j).hom := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, inj_descL]; exact (hom_sm A (s.ι.app j)).symm
    exact e1.trans e2.symm)
  fac s j := Mod.hom_ext _ _ (hc.fac _ j)
  uniq s m hm := Mod.hom_ext _ _ (hc.uniq ((Mod.forget A).mapCocone s) m.hom fun j =>
    congrArg Mod.Hom.hom (hm j))

end colimits

/-- The forgetful functor creates colimits of shape `J` when every `X ⊗ -` preserves them. -/
noncomputable instance createsColimitsOfShape [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)] :
    CreatesColimitsOfShape J (Mod.forget (D := C) A) where
  CreatesColimit {K} := createsColimitOfReflectsIso fun c hc =>
    { liftedCocone := colimCocone hc
      validLift := Cocone.ext (Iso.refl _) (fun j => Category.comp_id _)
      makesColimit := colimCoconeIsColimit hc }

end StableAdams.SectionedFibrationClassification.SymSp.ModLim
