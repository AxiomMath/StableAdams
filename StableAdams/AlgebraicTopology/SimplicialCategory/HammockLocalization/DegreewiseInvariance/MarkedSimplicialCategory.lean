module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectSimplicialCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.TwoSidedGrothendieckNaturality
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked fixed-object simplicial categories and reindexing of Grothendieck constructions

Generic layer for `degreewise-hammock-relative-homotopy-invariance`.

* `mSCat M ob`: for a degreewise marking `M` of `C` and `ob : O → C`, the fixed-object simplicial
  category (`TwoSidedGrothendieckInvariance.FixedObj.SCat O`) with hom simplicial sets the marked simplices
  `U_k(ob a, ob b)`; `eW M ob k : Lev (mSCat M ob) k ⥤ WCat (M.U k)` compares its degree-`k`
  category with the wide subcategory of marked arrows; it commutes strictly with the simplex
  operators (`trF_eW`) and, for bijective `ob`, is bijective on objects and fully faithful;
* `isIso_nerveMap_of_bijective`: a functor bijective on objects and fully faithful induces an
  isomorphism of nerves; `isIso_nerveMap_qMap_reidx`: hence so does reindexing a two-sided
  Grothendieck construction along such a change of base.
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar

/-! ### Functors bijective on objects and fully faithful -/

section Bij

variable {A B : Type u} [Category.{u} A] [Category.{u} B] (Φ : A ⥤ B)
  (hΦ : Function.Bijective Φ.obj) [Φ.Full] [Φ.Faithful]

lemma hob (b : B) : Φ.obj ((Equiv.ofBijective _ hΦ).symm b) = b :=
  Equiv.ofBijective_apply_symm_apply _ _ _

lemma hob' (a : A) : (Equiv.ofBijective _ hΦ).symm (Φ.obj a) = a :=
  Equiv.ofBijective_symm_apply_apply _ _ _

/-- The inverse of a functor bijective on objects and fully faithful. -/
noncomputable def invFun : B ⥤ A where
  obj b := (Equiv.ofBijective _ hΦ).symm b
  map {b b'} f := Φ.preimage (eqToHom (hob Φ hΦ b) ≫ f ≫ eqToHom (hob Φ hΦ b').symm)
  map_id b := Φ.map_injective (by simp)
  map_comp f g := Φ.map_injective (by simp)

lemma invFun_comp : invFun Φ hΦ ⋙ Φ = 𝟭 B := by
  refine CategoryTheory.Functor.ext (fun b => hob Φ hΦ b) fun b b' f => ?_
  simp [invFun]

lemma hob'' (a : A) : (Φ ⋙ invFun Φ hΦ).obj a = (𝟭 A).obj a := hob' Φ hΦ a

omit [Φ.Full] in
lemma preimage_heq [Φ.Full] {x x' a a' : A} (hx : x = a) (hx' : x' = a') (e1 : Φ.obj x = Φ.obj a)
    (e2 : Φ.obj a' = Φ.obj x') (f : a ⟶ a') :
    HEq (Φ.preimage (eqToHom e1 ≫ Φ.map f ≫ eqToHom e2)) f := by
  subst hx hx'
  simp

lemma comp_invFun : Φ ⋙ invFun Φ hΦ = 𝟭 A :=
  CategoryTheory.Functor.hext (fun a => hob'' Φ hΦ a) fun a a' f =>
    preimage_heq Φ (hob' Φ hΦ a) (hob' Φ hΦ a') _ _ f

include hΦ in
/-- **A functor bijective on objects and fully faithful induces an isomorphism of nerves.** -/
lemma isIso_nerveMap_of_bijective : IsIso (nerveMap Φ) := by
  refine ⟨nerveMap (invFun Φ hΦ), ?_, ?_⟩
  · change nerveMap (Φ ⋙ invFun Φ hΦ) = _
    rw [comp_invFun]; rfl
  · change nerveMap (invFun Φ hΦ ⋙ Φ) = _
    rw [invFun_comp]; rfl

end Bij

/-! ### Marked fixed-object simplicial categories -/

section Marked

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C) {O : Type u}
  (ob : O → C)

/-- The marked simplices `U_k(ob a, ob b)`. -/
def mHom (a b : O) : SSet.{u} where
  obj k := {f : toDeg k.unop.len (ob a) ⟶ toDeg k.unop.len (ob b) // M.U k.unop.len f}
  map {k k'} θ := TypeCat.ofHom fun f => ⟨(opF θ.unop).map f.1, M.compat θ.unop _ f.2⟩
  map_id k := by
    ext f
    exact Functor.map_id_apply (sHom (ob a) (ob b)) _ f.1
  map_comp θ θ' := by
    ext f
    exact Functor.map_comp_apply (sHom (ob a) (ob b)) θ θ' f.1

/-- **The marked fixed-object simplicial category** with object set `O`. -/
def mSCat : SCat O where
  Hom := mHom M ob
  id z k := ⟨𝟙 (toDeg k.unop.len (ob z)), (M.U _).id_mem _⟩
  comp f g := ⟨f.1 ≫ g.1, (M.U _).comp_mem _ _ f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
  map_id := fun z {_ _} θ => Subtype.ext ((opF θ.unop).map_id (toDeg _ (ob z)))
  map_comp := fun {_ _ _ _ _} θ f g => Subtype.ext ((opF θ.unop).map_comp f.1 g.1)

/-- The degree-`k` category of `mSCat` compared with the marked arrows of `C_k`. -/
def eW (k : SimplexCategoryᵒᵖ) : Lev (mSCat M ob) k ⥤ WCat (M.U k.unop.len) where
  obj a := ⟨toDeg k.unop.len (ob a)⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `eW` commutes with the simplex operators. -/
lemma trF_eW {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    trF (mSCat M ob) θ ⋙ eW M ob k' = eW M ob k ⋙ wMap (opF θ.unop) (M.compat θ.unop) := rfl

instance (k : SimplexCategoryᵒᵖ) : (eW M ob k).Faithful where
  map_injective h := Subtype.ext (congrArg (fun φ => φ.hom) h)

instance (k : SimplexCategoryᵒᵖ) : (eW M ob k).Full where
  map_surjective f := ⟨⟨f.hom, f.property⟩, rfl⟩

lemma eW_bijective (hob : Function.Bijective ob) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (eW M ob k).obj := by
  refine ⟨fun a b h => hob.1 (congrArg (fun z => z.obj) h), fun z => ?_⟩
  obtain ⟨a, ha⟩ := hob.2 z.obj
  exact ⟨a, by cases z; cases ha; rfl⟩

end Marked

/-! ### Reindexing a two-sided Grothendieck construction -/

section Reindex

variable {W W' : Type u} [SmallCategory W] [SmallCategory W'] (v : W ⥤ W')
  (F' : W'ᵒᵖ ⥤ Cat.{u, u}) (G' : W' ⥤ Cat.{u, u})

/-- The reindexing data `(W, v^op ⋙ F', v ⋙ G') ⟶ (W', F', G')`. -/
def reidx : TSData.Hom ⟨W, v.op ⋙ F', v ⋙ G'⟩ ⟨W', F', G'⟩ := ⟨v, 𝟙 _, 𝟙 _⟩

variable (hv : Function.Bijective v.obj) [v.Full] [v.Faithful]

include hv in
lemma qMap_reidx_bijective :
    Function.Bijective (qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).obj := by
  refine ⟨fun X Y h => ?_, fun Y => ?_⟩
  · rcases X with ⟨w, A, B⟩
    rcases Y with ⟨w', A', B'⟩
    change (⟨v.obj w, A, B⟩ : Obj F' G') = ⟨v.obj w', A', B'⟩ at h
    have h1 : v.obj w = v.obj w' := congrArg Obj.w h
    obtain rfl := hv.1 h1
    simp only [Obj.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rcases Y with ⟨w', A', B'⟩
    obtain ⟨w, rfl⟩ := hv.2 w'
    exact ⟨⟨w, A', B'⟩, rfl⟩

instance qMap_reidx_faithful :
    (qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).Faithful where
  map_injective {X Y} f g h := by
    have hu' : Hom.u f = Hom.u g := v.map_injective (congrArg (fun φ => Hom.u φ) h)
    refine hom_ext' f g hu' ?_ ?_
    · have ha : HEq (Hom.a ((qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).map f))
          (Hom.a ((qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).map g)) := by rw [h]
      exact eq_of_heq ((comp_eqToHom_heq _ _).trans (((comp_eqToHom_heq _ _).symm.trans
        ha).trans (comp_eqToHom_heq _ _)))
    · have hb : HEq (Hom.b ((qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).map f))
          (Hom.b ((qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).map g)) := by rw [h]
      exact eq_of_heq ((eqToHom_comp_heq _ _).trans (((eqToHom_comp_heq _ _).symm.trans
        hb).trans (eqToHom_comp_heq _ _)))

instance qMap_reidx_full :
    (qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _)).Full where
  map_surjective {X Y} φ := by
    have hu : v.map (v.preimage (Hom.u φ)) = Hom.u φ := v.map_preimage _
    refine ⟨⟨v.preimage (Hom.u φ), Hom.a φ ≫ eqToHom (congrArg
        (fun u : v.obj X.w ⟶ v.obj Y.w => (F'.map u.op).toFunctor.obj Y.A) hu.symm),
      eqToHom (congrArg (fun u : v.obj X.w ⟶ v.obj Y.w => (G'.map u).toFunctor.obj X.B) hu) ≫
        Hom.b φ⟩, eq_of_heq (hom_hext rfl rfl _ _ (heq_of_eq hu) ?_ ?_)⟩
    · exact (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)
    · exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)

include hv in
/-- **Reindexing along a change of base bijective on objects and fully faithful induces an
isomorphism of nerves.** -/
lemma isIso_nerveMap_qMap_reidx :
    IsIso (nerveMap (qMap (F := v.op ⋙ F') (G := v ⋙ G') v (𝟙 _) (𝟙 _))) :=
  isIso_nerveMap_of_bijective _ (qMap_reidx_bijective v F' G' hv)

end Reindex

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
