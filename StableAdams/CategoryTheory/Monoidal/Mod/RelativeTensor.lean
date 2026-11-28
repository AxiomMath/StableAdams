module

public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Bicategory.End
public import StableAdams.CategoryTheory.Monoidal.Mod.Limits
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative tensor products of modules over a commutative monoid (generic support)

  `E ⊗_R D := coequalizer (E ⊗ R) ⊗ D ⇉ E ⊗ D`

(first arrow: the right action of `E` through the symmetry, second: the left action of `D`) is
Mathlib's `Bimod.TensorBimod.X`, with the left action induced from `E`.  We obtain
`MonoidalCategory (Mod C R)` (`relMonoidal`), induced along the faithful functor to bimodules,
with unit the regular module `R`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification.SymSp.RelSmash

open ModLim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]

/-- The monoid `R` as a bundled monoid object. -/
abbrev RM : Mon C := Mon.mk R

lemma mul_sm_flip (X : C) [ModObj R X] :
    R ◁ sm R X ≫ sm R X = (α_ R R X).inv ≫ μ ▷ X ≫ sm R X := by
  rw [mul_sm, Iso.inv_hom_id_assoc]

/-- A left module over the commutative monoid `R` is an `R`-`R`-bimodule, the right action being
`M ⊗ R --β--> R ⊗ M --γ--> M`. -/
@[simps]
abbrev bimodObj (M : Mod C R) : Bimod (RM R) (RM R) where
  X := M.X
  actLeft := sm R M.X
  one_actLeft := one_sm R M.X
  left_assoc := mul_sm R M.X
  actRight := (β_ M.X R).hom ≫ sm R M.X
  actRight_one := by
    change M.X ◁ η ≫ (β_ M.X R).hom ≫ sm R M.X = (ρ_ M.X).hom
    rw [braiding_naturality_right_assoc, one_sm, braiding_leftUnitor]
  right_assoc := by
    change M.X ◁ μ ≫ (β_ M.X R).hom ≫ sm R M.X =
      (α_ M.X R R).inv ≫ ((β_ M.X R).hom ≫ sm R M.X) ▷ R ≫ (β_ M.X R).hom ≫ sm R M.X
    rw [braiding_naturality_right_assoc, ← IsCommMonObj.mul_comm R, comp_whiskerRight_assoc,
      mul_sm, comp_whiskerRight_assoc, braiding_naturality_left_assoc]
    simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, Category.assoc]
  middle_assoc := by
    change sm R M.X ▷ R ≫ (β_ M.X R).hom ≫ sm R M.X =
      (α_ R M.X R).hom ≫ R ◁ ((β_ M.X R).hom ≫ sm R M.X) ≫ sm R M.X
    rw [braiding_naturality_left_assoc, mul_sm_flip, MonoidalCategory.whiskerLeft_comp_assoc,
      mul_sm_flip]
    simp only [braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]

/-- Module maps are bimodule maps. -/
@[simps]
def bimodMap {M N : Mod C R} (f : M ⟶ N) : bimodObj R M ⟶ bimodObj R N where
  hom := f.hom
  left_act_hom := hom_sm R f
  right_act_hom := by
    change ((β_ M.X R).hom ≫ sm R M.X) ≫ f.hom = f.hom ▷ R ≫ (β_ N.X R).hom ≫ sm R N.X
    rw [Category.assoc, hom_sm R f, braiding_naturality_left_assoc]

/-- The functor from modules to bimodules. -/
@[simps]
abbrev toBimod : Mod C R ⥤ Bimod (RM R) (RM R) where
  obj := bimodObj R
  map := bimodMap R

instance : (toBimod R).Faithful where
  map_injective h := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom h)

/-- A bimodule map between the bimodules of two modules is a module map. -/
def preimage {M N : Mod C R} (f : bimodObj R M ⟶ bimodObj R N) : M ⟶ N :=
  homMk R f.hom f.left_act_hom

@[simp] lemma preimage_hom {M N : Mod C R} (f : bimodObj R M ⟶ bimodObj R N) :
    (preimage R f).hom = f.hom := rfl

/-- A bimodule isomorphism between the bimodules of two modules is a module isomorphism. -/
def preimageIso {M N : Mod C R} (e : bimodObj R M ≅ bimodObj R N) : M ≅ N where
  hom := preimage R e.hom
  inv := preimage R e.inv
  hom_inv_id := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom e.hom_inv_id)
  inv_hom_id := Mod.hom_ext _ _ (congrArg Bimod.Hom.hom e.inv_hom_id)

@[simp] lemma preimageIso_hom_hom {M N : Mod C R} (e : bimodObj R M ≅ bimodObj R N) :
    (preimageIso R e).hom.hom = e.hom.hom := rfl

@[simp] lemma preimageIso_inv_hom {M N : Mod C R} (e : bimodObj R M ≅ bimodObj R N) :
    (preimageIso R e).inv.hom = e.inv.hom := rfl

section Tensor

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The left action on a tensor bimodule. -/
noncomputable instance tensorModObj (P Q : Bimod (RM R) (RM R)) :
    ModObj R (P.tensorBimod Q).X where
  smul := Bimod.TensorBimod.actLeft P Q
  one_smul := Bimod.TensorBimod.one_act_left' P Q
  mul_smul := Bimod.TensorBimod.left_assoc' P Q

/-- The relative tensor product `E ⊗_R D`: the coequalizer of
`(E ⊗ R) ⊗ D ⇉ E ⊗ D` (right action of `E` through the symmetry, left action of `D`), with the
left action of `E`. -/
noncomputable abbrev relTensor (E D : Mod C R) : Mod C R :=
  ⟨((bimodObj R E).tensorBimod (bimodObj R D)).X⟩

lemma relTensor_X (E D : Mod C R) :
    (relTensor R E D).X = coequalizer (((β_ E.X R).hom ≫ sm R E.X) ▷ D.X)
      ((α_ E.X R D.X).hom ≫ E.X ◁ sm R D.X) := rfl

/-- The quotient map of a tensor bimodule. -/
noncomputable def bπ {M : Mon C} (P Q : Bimod M M) : P.X ⊗ Q.X ⟶ (P.tensorBimod Q).X :=
  coequalizer.π _ _

/-- The quotient map `E ⊗ D ⟶ E ⊗_R D`. -/
noncomputable abbrev relπ (E D : Mod C R) : E.X ⊗ D.X ⟶ (relTensor R E D).X :=
  bπ (bimodObj R E) (bimodObj R D)

lemma relπ_condition (E D : Mod C R) :
    ((β_ E.X R).hom ≫ sm R E.X) ▷ D.X ≫ relπ R E D =
      (α_ E.X R D.X).hom ≫ E.X ◁ sm R D.X ≫ relπ R E D := by
  rw [← Category.assoc]; exact coequalizer.condition _ _

instance {M : Mon C} (P Q : Bimod M M) : Epi (bπ P Q) := coequalizer.π_epi

instance epi_bπ_whiskerRight {M : Mon C} (P Q : Bimod M M) (X : C) : Epi (bπ P Q ▷ X) :=
  map_π_epi (tensorRight X) _ _

instance epi_whiskerLeft_bπ {M : Mon C} (P Q : Bimod M M) (X : C) : Epi (X ◁ bπ P Q) :=
  map_π_epi (tensorLeft X) _ _

instance (E D : Mod C R) : Epi (relπ R E D) := coequalizer.π_epi

instance epi_relπ_whiskerRight (E D : Mod C R) (X : C) : Epi (relπ R E D ▷ X) :=
  map_π_epi (tensorRight X) _ _

instance epi_whiskerLeft_relπ (E D : Mod C R) (X : C) : Epi (X ◁ relπ R E D) :=
  map_π_epi (tensorLeft X) _ _

lemma relπ_hom_ext {E D : Mod C R} {T : C} {f g : (relTensor R E D).X ⟶ T}
    (h : relπ R E D ≫ f = relπ R E D ≫ g) : f = g := coequalizer.hom_ext h

/-- A balanced map out of `E ⊗ D` descends to the relative tensor product. -/
noncomputable def relDesc {E D : Mod C R} {T : C} (k : E.X ⊗ D.X ⟶ T)
    (hk : ((β_ E.X R).hom ≫ sm R E.X) ▷ D.X ≫ k = (α_ E.X R D.X).hom ≫ E.X ◁ sm R D.X ≫ k) :
    (relTensor R E D).X ⟶ T :=
  coequalizer.desc k (hk.trans (Category.assoc _ _ _).symm)

@[reassoc (attr := simp)]
lemma relπ_relDesc {E D : Mod C R} {T : C} (k : E.X ⊗ D.X ⟶ T) (hk) :
    relπ R E D ≫ relDesc R k hk = k := coequalizer.π_desc _ _

/-- The action on the relative tensor product is induced by the action on `E`. -/
@[reassoc]
lemma whiskerLeft_relπ_sm (E D : Mod C R) :
    R ◁ relπ R E D ≫ sm R (relTensor R E D).X = (α_ R E.X D.X).inv ≫ sm R E.X ▷ D.X ≫ relπ R E D :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft (bimodObj R E) (bimodObj R D)

/-- The right action of the tensor bimodule. -/
noncomputable def relActR (E D : Mod C R) : (relTensor R E D).X ⊗ R ⟶ (relTensor R E D).X :=
  Bimod.TensorBimod.actRight (bimodObj R E) (bimodObj R D)

lemma relπ_whiskerRight_actRight (E D : Mod C R) :
    relπ R E D ▷ R ≫ relActR R E D =
      (α_ E.X D.X R).hom ≫ E.X ◁ ((β_ D.X R).hom ≫ sm R D.X) ≫ relπ R E D :=
  Bimod.TensorBimod.π_tensor_id_actRight (bimodObj R E) (bimodObj R D)

/-- The right action of the tensor bimodule is the left action through the symmetry. -/
lemma relActR_eq (E D : Mod C R) :
    relActR R E D = (β_ _ R).hom ≫ sm R (relTensor R E D).X := by
  refine (cancel_epi (relπ R E D ▷ R)).1 ?_
  rw [relπ_whiskerRight_actRight, braiding_naturality_left_assoc, whiskerLeft_relπ_sm,
    MonoidalCategory.whiskerLeft_comp_assoc]
  have h := relπ_condition R E D
  rw [← cancel_epi (α_ E.X R D.X).inv, Iso.inv_hom_id_assoc] at h
  rw [← h]
  simp only [braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

section Induced

attribute [local instance] Bimod.monBicategory

/-- The functor to the monoidal category of `R`-`R`-bimodules. -/
noncomputable abbrev toEnd : Mod C R ⥤ EndMonoidal (RM R) := toBimod R

instance : (toEnd R).Faithful := inferInstanceAs (toBimod R).Faithful

lemma toEnd_obj (M : Mod C R) : (toEnd R).obj M = bimodObj R M := rfl

lemma toEnd_map {M N : Mod C R} (f : M ⟶ N) : ((toEnd R).map f).hom = f.hom := rfl

section bπ

variable {M : Mon C}

@[reassoc]
lemma bπ_tensorHom {P P' Q Q' : EndMonoidal M} (f : P ⟶ P') (g : Q ⟶ Q') :
    bπ P Q ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ bπ P' Q' := by
  change _ ≫ (colimMap _ ≫ colimMap _) = _
  rw [bπ, ι_colimMap_assoc]
  erw [ι_colimMap]
  rw [MonoidalCategory.tensorHom_def, Category.assoc]; rfl

@[reassoc]
lemma bπ_assoc (P Q L : EndMonoidal M) :
    (bπ P Q ▷ L.X) ≫ bπ (P ⊗ Q : EndMonoidal M) L ≫ (α_ P Q L).hom.hom =
      (α_ _ _ _).hom ≫ (P.X ◁ bπ Q L) ≫ bπ P (Q ⊗ L : EndMonoidal M) := by
  change _ ≫ _ ≫ Bimod.AssociatorBimod.hom P Q L = _
  rw [Bimod.AssociatorBimod.hom, bπ]
  erw [coequalizer.π_desc]
  rw [Bimod.AssociatorBimod.homAux]
  exact π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _

@[reassoc]
lemma bπ_leftUnitor (P : EndMonoidal M) :
    bπ (𝟙_ (EndMonoidal M)) P ≫ (λ_ P).hom.hom = P.actLeft := by
  change _ ≫ Bimod.LeftUnitorBimod.hom P = _
  exact coequalizer.π_desc _ _

@[reassoc]
lemma bπ_rightUnitor (P : EndMonoidal M) :
    bπ P (𝟙_ (EndMonoidal M)) ≫ (ρ_ P).hom.hom = P.actRight := by
  change _ ≫ Bimod.RightUnitorBimod.hom P = _
  exact coequalizer.π_desc _ _

end bπ

/-- `preimage`, typed in the endomorphism monoidal category. -/
def preimageE {M N : Mod C R} (f : (toEnd R).obj M ⟶ (toEnd R).obj N) : M ⟶ N := preimage R f

/-- `preimageIso`, typed in the endomorphism monoidal category. -/
def preimageIsoE {M N : Mod C R} (e : (toEnd R).obj M ≅ (toEnd R).obj N) : M ≅ N :=
  preimageIso R e

@[simp] lemma toEnd_map_preimageE {M N : Mod C R} (f : (toEnd R).obj M ⟶ (toEnd R).obj N) :
    (toEnd R).map (preimageE R f) = f := Bimod.hom_ext _ _ rfl

@[simp] lemma toEnd_map_preimageIsoE_hom {M N : Mod C R} (e : (toEnd R).obj M ≅ (toEnd R).obj N) :
    (toEnd R).map (preimageIsoE R e).hom = e.hom := Bimod.hom_ext _ _ rfl

/-- `bimodObj (E ⊗_R D)` is the tensor bimodule. -/
noncomputable def μIso (E D : Mod C R) :
    (toEnd R).obj E ⊗ (toEnd R).obj D ≅ (toEnd R).obj (relTensor R E D) :=
  Bimod.isoOfIso (Iso.refl _)
    (by erw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl) (by
    change relActR R E D ≫ 𝟙 _ = 𝟙 _ ▷ R ≫ (β_ _ R).hom ≫ sm R (relTensor R E D).X
    rw [relActR_eq]; simp)

@[simp] lemma μIso_hom_hom (E D : Mod C R) : (μIso R E D).hom.hom = 𝟙 _ := rfl
@[simp] lemma μIso_inv_hom (E D : Mod C R) : (μIso R E D).inv.hom = 𝟙 _ := rfl

/-- `bimodObj R` of the regular module is the regular bimodule. -/
noncomputable def εIso : 𝟙_ (EndMonoidal (RM R)) ≅ (toEnd R).obj (Mod.regular R) :=
  Bimod.isoOfIso (Iso.refl _)
    (by erw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl) (by
    change μ ≫ 𝟙 _ = 𝟙 _ ▷ R ≫ (β_ R R).hom ≫ μ
    rw [IsCommMonObj.mul_comm]; simp)

@[simp] lemma εIso_hom_hom : (εIso R).hom.hom = 𝟙 _ := rfl
@[simp] lemma εIso_inv_hom : (εIso R).inv.hom = 𝟙 _ := rfl

/-- The monoidal data on modules. -/
@[instance_reducible]
noncomputable def relMonoidalStruct : MonoidalCategoryStruct (Mod C R) where
  tensorObj := relTensor R
  whiskerLeft E _ _ g := preimageE R ((μIso R _ _).inv ≫ ((toEnd R).obj E ◁ (toEnd R).map g) ≫
    (μIso R _ _).hom)
  whiskerRight f G := preimageE R ((μIso R _ _).inv ≫ ((toEnd R).map f ▷ (toEnd R).obj G) ≫
    (μIso R _ _).hom)
  tensorHom f g := preimageE R ((μIso R _ _).inv ≫ ((toEnd R).map f ⊗ₘ (toEnd R).map g) ≫
    (μIso R _ _).hom)
  tensorUnit := Mod.regular R
  associator E D G := preimageIsoE R (((μIso R _ _).symm ≪≫ ((μIso R _ _).symm ⊗ᵢ .refl _))
        ≪≫ α_ ((toEnd R).obj E) ((toEnd R).obj D) ((toEnd R).obj G)
        ≪≫ ((.refl _ ⊗ᵢ μIso R _ _) ≪≫ μIso R _ _))
  leftUnitor E := preimageIsoE R (((μIso R _ _).symm ≪≫ ((εIso R).symm ⊗ᵢ .refl _)) ≪≫
    λ_ ((toEnd R).obj E))
  rightUnitor E := preimageIsoE R (((μIso R _ _).symm ≪≫ (.refl _ ⊗ᵢ (εIso R).symm)) ≪≫
    ρ_ ((toEnd R).obj E))

attribute [local instance] relMonoidalStruct in
/-- The inducing data. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (toEnd R) where
  μIso := μIso R
  whiskerLeft_eq _ _ _ _ := toEnd_map_preimageE R _
  whiskerRight_eq _ _ := toEnd_map_preimageE R _
  tensorHom_eq _ _ := toEnd_map_preimageE R _
  εIso := εIso R
  associator_eq _ _ _ := toEnd_map_preimageIsoE_hom R _
  leftUnitor_eq _ := toEnd_map_preimageIsoE_hom R _
  rightUnitor_eq _ := toEnd_map_preimageIsoE_hom R _

end Induced

/-- **The relative tensor product makes `R`-modules a monoidal category** with unit the regular
module; `E ⊗ D` is the coequalizer `relTensor R E D`. -/
noncomputable instance relMonoidal : MonoidalCategory (Mod C R) :=
  letI := Bimod.monBicategory (C := C)
  letI := relMonoidalStruct R
  Monoidal.induced (toEnd R) (inducingData R)

lemma tensorObj_eq (E D : Mod C R) : E ⊗ D = relTensor R E D := rfl

lemma tensorUnit_eq : 𝟙_ (Mod C R) = Mod.regular R := rfl

@[reassoc (attr := simp)]
lemma relπ_whiskerLeft (E : Mod C R) {D D' : Mod C R} (g : D ⟶ D') :
    relπ R E D ≫ (E ◁ g).hom = E.X ◁ g.hom ≫ relπ R E D' := by
  change relπ R E D ≫ (𝟙 _ ≫ colimMap _ ≫ 𝟙 _) = _
  erw [Category.id_comp, Category.comp_id]
  exact ι_colimMap _ _

@[reassoc (attr := simp)]
lemma relπ_whiskerRight {E E' : Mod C R} (f : E ⟶ E') (D : Mod C R) :
    relπ R E D ≫ (f ▷ D).hom = f.hom ▷ D.X ≫ relπ R E' D := by
  change relπ R E D ≫ (𝟙 _ ≫ colimMap _ ≫ 𝟙 _) = _
  erw [Category.id_comp, Category.comp_id]
  exact ι_colimMap _ _

section Struct

attribute [local instance] Bimod.monBicategory

lemma relπ_μinv (E D G : Mod C R) :
    relπ R (E ⊗ D) G ≫ ((μIso R E D).inv ⊗ₘ 𝟙 ((toEnd R).obj G)).hom =
      bπ ((toEnd R).obj E ⊗ (toEnd R).obj D : EndMonoidal (RM R)) ((toEnd R).obj G) := by
  refine (bπ_tensorHom (P := (toEnd R).obj (relTensor R E D)) (Q := (toEnd R).obj G)
    ((μIso R E D).inv) (𝟙 ((toEnd R).obj G))).trans ?_
  erw [μIso_inv_hom, Bimod.id_hom', id_tensorHom_id, Category.id_comp]

lemma relπ_μhom (E D G : Mod C R) :
    bπ ((toEnd R).obj E) ((toEnd R).obj D ⊗ (toEnd R).obj G : EndMonoidal (RM R)) ≫
      (𝟙 ((toEnd R).obj E) ⊗ₘ (μIso R D G).hom).hom = relπ R E (D ⊗ G) := by
  refine (bπ_tensorHom (P := (toEnd R).obj E) (Q := (toEnd R).obj D ⊗ (toEnd R).obj G)
    (𝟙 ((toEnd R).obj E)) ((μIso R D G).hom)).trans ?_
  erw [μIso_hom_hom, Bimod.id_hom', id_tensorHom_id, Category.id_comp]
  rfl

/-- The associator on generators: `(e ⊗ d) ⊗ g ↦ e ⊗ (d ⊗ g)`. -/
@[reassoc]
lemma relπ_associator_hom (E D G : Mod C R) :
    relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G ≫ (α_ E D G).hom.hom =
      (α_ _ _ _).hom ≫ E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) := by
  change _ ≫ _ ≫ (preimageIsoE R _).hom.hom = _
  simp only [preimageIsoE, preimageIso_hom_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom]
  simp only [Bimod.comp_hom', μIso_inv_hom, μIso_hom_hom, Category.comp_id]
  erw [Category.id_comp]
  rw [reassoc_of% relπ_μinv]
  erw [bπ_assoc_assoc ((toEnd R).obj E) ((toEnd R).obj D) ((toEnd R).obj G)]
  rw [relπ_μhom]

@[reassoc]
lemma relπ_associator_inv (E D G : Mod C R) :
    E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) ≫ (α_ E D G).inv.hom =
      (α_ _ _ _).inv ≫ relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G := by
  rw [← cancel_epi (α_ E.X D.X G.X).hom, ← relπ_associator_hom_assoc, ← Mod.comp_hom',
    Iso.hom_inv_id, Mod.id_hom', Iso.hom_inv_id_assoc]
  erw [Category.comp_id]

/-- The left unitor on generators is the action. -/
@[reassoc]
lemma relπ_leftUnitor (E : Mod C R) :
    relπ R (𝟙_ (Mod C R)) E ≫ (λ_ E).hom.hom = sm R E.X := by
  change _ ≫ (preimageIsoE R _).hom.hom = _
  simp only [preimageIsoE, preimageIso_hom_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, Bimod.comp_hom', μIso_inv_hom]
  erw [Category.id_comp]
  refine (bπ_tensorHom_assoc (P := (toEnd R).obj (Mod.regular R)) (Q := (toEnd R).obj E)
    ((εIso R).inv) (𝟙 ((toEnd R).obj E)) _).trans ?_
  erw [εIso_inv_hom, Bimod.id_hom', id_tensorHom_id, Category.id_comp]
  exact bπ_leftUnitor _

/-- The right unitor on generators is the action through the symmetry. -/
@[reassoc]
lemma relπ_rightUnitor (E : Mod C R) :
    relπ R E (𝟙_ (Mod C R)) ≫ (ρ_ E).hom.hom = (β_ E.X R).hom ≫ sm R E.X := by
  change _ ≫ (preimageIsoE R _).hom.hom = _
  simp only [preimageIsoE, preimageIso_hom_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, Bimod.comp_hom', μIso_inv_hom]
  erw [Category.id_comp]
  refine (bπ_tensorHom_assoc (P := (toEnd R).obj E) (Q := (toEnd R).obj (Mod.regular R))
    (𝟙 ((toEnd R).obj E)) ((εIso R).inv) _).trans ?_
  change (𝟙 E.X ⊗ₘ 𝟙 R) ≫ bπ ((toEnd R).obj E) (𝟙_ (EndMonoidal (RM R))) ≫
    (ρ_ ((toEnd R).obj E)).hom.hom = _
  erw [id_tensorHom_id, Category.id_comp]
  exact bπ_rightUnitor _

@[reassoc]
lemma relπ_tensorHom {E E' D D' : Mod C R} (f : E ⟶ E') (g : D ⟶ D') :
    relπ R E D ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ relπ R E' D' := by
  change relπ R E D ≫ (𝟙 _ ≫ ((toEnd R).map f ⊗ₘ (toEnd R).map g).hom ≫ 𝟙 _) = _
  erw [Category.id_comp, Category.comp_id]
  exact bπ_tensorHom _ _

end Struct

section Braiding

lemma perm_aux (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv := by
  rw [braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
    id_whiskerRight, Category.comp_id]

lemma relπ_condition' (E D : Mod C R) :
    E.X ◁ sm R D.X ≫ relπ R E D =
      (α_ E.X R D.X).inv ≫ ((β_ E.X R).hom ≫ sm R E.X) ▷ D.X ≫ relπ R E D := by
  rw [relπ_condition, Iso.inv_hom_id_assoc]

lemma braid_balanced (E D : Mod C R) :
    ((β_ E.X R).hom ≫ sm R E.X) ▷ D.X ≫ (β_ E.X D.X).hom ≫ relπ R D E =
      (α_ E.X R D.X).hom ≫ E.X ◁ sm R D.X ≫ (β_ E.X D.X).hom ≫ relπ R D E := by
  rw [braiding_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp_assoc, relπ_condition',
    ← braiding_naturality_left_assoc, comp_whiskerRight_assoc, reassoc_of% perm_aux,
    braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The braiding of the relative tensor product, descended from the symmetry. -/
noncomputable def relBraidHom (E D : Mod C R) : E ⊗ D ⟶ D ⊗ E :=
  homMk R (relDesc R ((β_ E.X D.X).hom ≫ relπ R D E) (braid_balanced R E D)) (by
    refine (cancel_epi (R ◁ relπ R E D)).1 ?_
    change R ◁ relπ R E D ≫ sm R (relTensor R E D).X ≫ _ =
      R ◁ relπ R E D ≫ R ◁ _ ≫ sm R (relTensor R D E).X
    rw [whiskerLeft_relπ_sm_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, relπ_relDesc,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_relπ_sm,
      braiding_naturality_left_assoc, relπ_condition', comp_whiskerRight_assoc,
      reassoc_of% perm_aux]
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

@[reassoc (attr := simp)]
lemma relπ_relBraidHom (E D : Mod C R) :
    relπ R E D ≫ (relBraidHom R E D).hom = (β_ E.X D.X).hom ≫ relπ R D E :=
  relπ_relDesc R _ (braid_balanced R E D)

/-- The braiding isomorphism `E ⊗_R D ≅ D ⊗_R E`. -/
noncomputable def relBraid (E D : Mod C R) : E ⊗ D ≅ D ⊗ E where
  hom := relBraidHom R E D
  inv := relBraidHom R D E
  hom_inv_id := Mod.hom_ext _ _ (relπ_hom_ext R (by simp; exact (Category.comp_id _).symm))
  inv_hom_id := Mod.hom_ext _ _ (relπ_hom_ext R (by simp; exact (Category.comp_id _).symm))

lemma relπ_hom_ext₃ {E D G : Mod C R} {T : C} {f g : ((E ⊗ D) ⊗ G).X ⟶ T}
    (h : relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G ≫ f = relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G ≫ g) :
    f = g :=
  relπ_hom_ext R ((cancel_epi (relπ R E D ▷ G.X)).1 h)

lemma relπ_hom_ext₃' {E D G : Mod C R} {T : C} {f g : (E ⊗ (D ⊗ G)).X ⟶ T}
    (h : E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) ≫ f = E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) ≫ g) :
    f = g :=
  relπ_hom_ext R ((cancel_epi (E.X ◁ relπ R D G)).1 h)

@[reassoc]
lemma relπ_whiskerRight_relBraidHom (E D : Mod C R) (X : C) :
    relπ R E D ▷ X ≫ (relBraidHom R E D).hom ▷ X = (β_ E.X D.X).hom ▷ X ≫ relπ R D E ▷ X := by
  rw [← comp_whiskerRight, relπ_relBraidHom, comp_whiskerRight]

@[reassoc]
lemma relπ_whiskerLeft_relBraidHom (E D : Mod C R) (X : C) :
    X ◁ relπ R E D ≫ X ◁ (relBraidHom R E D).hom = X ◁ (β_ E.X D.X).hom ≫ X ◁ relπ R D E := by
  rw [← MonoidalCategory.whiskerLeft_comp, relπ_relBraidHom, MonoidalCategory.whiskerLeft_comp]

/-- **The relative tensor product of modules over a commutative monoid is symmetric monoidal.** -/
noncomputable instance relSymmetric : SymmetricCategory (Mod C R) where
  braiding := relBraid R
  braiding_naturality_right E {D D'} g := by
    refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
    change relπ R E D ≫ (E ◁ g).hom ≫ (relBraidHom R E D').hom =
      relπ R E D ≫ (relBraidHom R E D).hom ≫ (g ▷ E).hom
    rw [relπ_whiskerLeft_assoc, relπ_relBraidHom, relπ_relBraidHom_assoc, relπ_whiskerRight,
      braiding_naturality_right_assoc]
  braiding_naturality_left {E E'} f D := by
    refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
    change relπ R E D ≫ (f ▷ D).hom ≫ (relBraidHom R E' D).hom =
      relπ R E D ≫ (relBraidHom R E D).hom ≫ (D ◁ f).hom
    rw [relπ_whiskerRight_assoc, relπ_relBraidHom, relπ_relBraidHom_assoc, relπ_whiskerLeft,
      braiding_naturality_left_assoc]
  hexagon_forward E D G := by
    refine Mod.hom_ext _ _ (relπ_hom_ext₃ R ?_)
    change relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G ≫ (α_ E D G).hom.hom ≫
        (relBraidHom R E (D ⊗ G)).hom ≫ (α_ D G E).hom.hom =
      relπ R E D ▷ G.X ≫ relπ R (E ⊗ D) G ≫ ((relBraidHom R E D) ▷ G).hom ≫
        (α_ D E G).hom.hom ≫ (D ◁ relBraidHom R E G).hom
    rw [relπ_associator_hom_assoc, relπ_relBraidHom_assoc]
    erw [braiding_naturality_right_assoc]
    rw [relπ_associator_hom, relπ_whiskerRight_assoc, relπ_whiskerRight_relBraidHom_assoc,
      relπ_associator_hom_assoc, relπ_whiskerLeft, relπ_whiskerLeft_relBraidHom_assoc,
      hexagon_forward_assoc]
  hexagon_reverse E D G := by
    refine Mod.hom_ext _ _ (relπ_hom_ext₃' R ?_)
    change E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) ≫ (α_ E D G).inv.hom ≫
        (relBraidHom R (E ⊗ D) G).hom ≫ (α_ G E D).inv.hom =
      E.X ◁ relπ R D G ≫ relπ R E (D ⊗ G) ≫ (E ◁ relBraidHom R D G).hom ≫
        (α_ E G D).inv.hom ≫ (relBraidHom R E G ▷ D).hom
    rw [relπ_associator_inv_assoc, relπ_relBraidHom_assoc]
    erw [braiding_naturality_left_assoc]
    rw [relπ_associator_inv, relπ_whiskerLeft_assoc, relπ_whiskerLeft_relBraidHom_assoc,
      relπ_associator_inv_assoc, relπ_whiskerRight, relπ_whiskerRight_relBraidHom_assoc,
      hexagon_reverse_assoc]
  symmetry E D := (relBraid R E D).hom_inv_id

lemma braiding_hom_eq (E D : Mod C R) : (β_ E D).hom = relBraidHom R E D := rfl

end Braiding

end Tensor

end StableAdams.SectionedFibrationClassification.SymSp.RelSmash
