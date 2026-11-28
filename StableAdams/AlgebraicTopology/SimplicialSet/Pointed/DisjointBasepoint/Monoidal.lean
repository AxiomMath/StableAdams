module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialEnrichment
import all Mathlib.CategoryTheory.Iso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The disjoint basepoint `(-)₊ : SSet ⥤ PointedSSet` is strong monoidal

For `plus K = Δ[0] ⨿ K` (`StableAdams.SectionedFibrationClassification.SymSp.plus`) and the smash monoidal structure of
Tau Ceti's `PointedSSet`:

* `plusO`: the levelwise-`Option` model of `(-)₊`, with `plusIso : plus ≅ plusO`;
* `plusOCore`: the strong monoidal structure of `plusO` — `K₊ ∧ L₊ ≅ (K × L)₊` (classes of pairs
  `[a, b] ↦ (a, b)` when both are not the basepoint) and `S⁰ ≅ Δ[0]₊`;
* `plusMonoidal`: the transported strong monoidal structure on the actual `plus`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet StableAdams.SectionedFibrationClassification.SymSp

/-- Levelwise `Option`. -/
def optS (K : SSet.{0}) : SSet.{0} where
  obj n := Option (K.obj n)
  map f := ↾(Option.map (fun x => K.map f x))
  map_id n := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

lemma optS_map (K : SSet.{0}) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (o : Option (K.obj n)) :
    (optS K).map f o = o.map (fun x => K.map f x) := rfl

/-- The basepoint `none`. -/
def optPt (K : SSet.{0}) : Δ[0] ⟶ optS K where
  app n := ↾fun _ => none
  naturality _ _ _ := rfl

/-- `Option.map` levelwise. -/
def optMap {K L : SSet.{0}} (g : K ⟶ L) : optS K ⟶ optS L where
  app n := ↾(Option.map (fun x => g.app n x))
  naturality n m f := by
    ext o
    cases o with
    | none => rfl
    | some x =>
      change some (g.app m (K.map f x)) = some (L.map f (g.app n x))
      rw [NatTrans.naturality_apply]

/-- The inclusion `K ⟶ K₊`. -/
def optSome (K : SSet.{0}) : K ⟶ optS K where
  app n := ↾some
  naturality _ _ _ := rfl

/-- **The levelwise-`Option` model of `(-)₊`.** -/
def plusO : SSet.{0} ⥤ PointedSSet.{0} where
  obj K := Under.mk (optPt K)
  map g := Under.homMk (optMap g) (by ext n x; rfl)
  map_id K := by
    apply Under.UnderMorphism.ext
    ext n o
    cases o <;> rfl
  map_comp f g := by
    apply Under.UnderMorphism.ext
    ext n o
    cases o <;> rfl

@[simp]
lemma plusO_point (K : SSet.{0}) (n : SimplexCategoryᵒᵖ) : (plusO.obj K).point n = none := rfl

lemma plusO_map_app {K L : SSet.{0}} (g : K ⟶ L) (n : SimplexCategoryᵒᵖ) (o : Option (K.obj n)) :
    (plusO.map g).right.app n o = o.map (fun x => g.app n x) := rfl

/-! ### `plus ≅ plusO` -/

/-- The inverse comparison `K₊ ⟶ Δ[0] ⨿ K`. -/
def plusInvR (K : SSet.{0}) : optS K ⟶ (Δ[0] ⨿ K : SSet.{0}) where
  app n := ↾fun o => match o with
    | none => (plus.obj K).point n
    | some x => (coprod.inr : K ⟶ Δ[0] ⨿ K).app n x
  naturality n m f := by
    ext o
    cases o with
    | none => exact (map_point (plus.obj K) f).symm
    | some x =>
      change (coprod.inr : K ⟶ Δ[0] ⨿ K).app m (K.map f x) = (Δ[0] ⨿ K).map f ((coprod.inr : K ⟶ Δ[0] ⨿ K).app n x)
      exact NatTrans.naturality_apply (coprod.inr : K ⟶ Δ[0] ⨿ K) f x

lemma plus_inl_app (K : SSet.{0}) (n : SimplexCategoryᵒᵖ) (c : Δ[0].obj n) :
    (coprod.inl : Δ[0] ⟶ Δ[0] ⨿ K).app n c = (plus.obj K).point n :=
  hom_app (plus.obj K) n c

/-- `Δ[0] ⨿ K ≅ K₊` levelwise. -/
def plusIsoR (K : SSet.{0}) : (Δ[0] ⨿ K : SSet.{0}) ≅ optS K where
  hom := coprod.desc (optPt K) (optSome K)
  inv := plusInvR K
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Category.comp_id]
      ext n c
      exact (plus_inl_app K n c).symm
    · rw [coprod.inr_desc_assoc, Category.comp_id]
      rfl
  inv_hom_id := by
    ext n o
    cases o with
    | none =>
      change (coprod.desc (optPt K) (optSome K)).app n ((coprod.inl : Δ[0] ⟶ Δ[0] ⨿ K).app n
        (SSet.stdSimplex.const 0 0 n)) = none
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc (optPt K) (optSome K)) n) _
    | some x =>
      change (coprod.desc (optPt K) (optSome K)).app n ((coprod.inr : K ⟶ Δ[0] ⨿ K).app n x) = some x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc (optPt K) (optSome K)) n) x

lemma plus_map_right' {K L : SSet.{0}} (g : K ⟶ L) : (plus.map g).right = coprod.map (𝟙 _) g := rfl

/-- **`plus ≅ plusO`.** -/
def plusIso : plus ≅ plusO :=
  NatIso.ofComponents (fun K => Under.isoMk (plusIsoR K) (coprod.inl_desc _ _))
    (fun {K L} g => by
      apply Under.UnderMorphism.ext
      change coprod.map (𝟙 _) g ≫ coprod.desc (optPt L) (optSome L) =
        coprod.desc (optPt K) (optSome K) ≫ optMap g
      apply coprod.hom_ext
      · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc]
        ext n c
        rfl
      · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc]
        ext n x
        rfl)

/-! ### The strong monoidal structure of `plusO` -/

/-- The pairing `K₊ × L₊ ⟶ (K × L)₊`. -/
def pairO (K L : SSet.{0}) : (plusO.obj K).right ⊗ (plusO.obj L).right ⟶ (plusO.obj (K ⊗ L)).right where
  app n := ↾fun z => Option.map₂ Prod.mk z.1 z.2
  naturality n m f := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- `K₊ ∧ L₊ ⟶ (K × L)₊`. -/
def μO (K L : SSet.{0}) : plusO.obj K ⊗ plusO.obj L ⟶ plusO.obj (K ⊗ L) :=
  smashLift (pairO K L) (fun _ _ => rfl) (fun _ x => by cases x <;> rfl)

@[simp]
lemma μO_app_smashMk (K L : SSet.{0}) (n : SimplexCategoryᵒᵖ) (a : Option (K.obj n))
    (b : Option (L.obj n)) :
    (μO K L).right.app n (smashMk (X := plusO.obj K) (Y := plusO.obj L) a b) = Option.map₂ Prod.mk a b := (rfl)

/-- `(K × L)₊ ⟶ K₊ ∧ L₊`. -/
def δOR (K L : SSet.{0}) : (plusO.obj (K ⊗ L)).right ⟶ (plusO.obj K ⊗ plusO.obj L).right where
  app n := ↾fun o => match o with
    | none => (plusO.obj K ⊗ plusO.obj L).point n
    | some z => smashMk (X := plusO.obj K) (Y := plusO.obj L) (some z.1) (some z.2)
  naturality n m f := by
    ext o
    cases o with
    | none => exact (map_point (plusO.obj K ⊗ plusO.obj L) f).symm
    | some z => exact rfl

def δO (K L : SSet.{0}) : plusO.obj (K ⊗ L) ⟶ plusO.obj K ⊗ plusO.obj L :=
  Under.homMk (δOR K L) (by
    ext n c
    rfl)

/-- **`K₊ ∧ L₊ ≅ (K × L)₊`.** -/
@[no_expose] def μOIso (K L : SSet.{0}) : plusO.obj K ⊗ plusO.obj L ≅ plusO.obj (K ⊗ L) where
  hom := μO K L
  inv := δO K L
  hom_inv_id := by
    ext n a b
    cases a with
    | none => exact (smashMk_point_left (X := plusO.obj K) (Y := plusO.obj L) b).symm
    | some x =>
      cases b with
      | none => exact (smashMk_point_right (X := plusO.obj K) (Y := plusO.obj L) (some x)).symm
      | some y => exact rfl
  inv_hom_id := by
    apply Under.UnderMorphism.ext
    ext n o
    cases o with
    | none => exact app_point (μO K L) n
    | some z => exact rfl

/-- The unit element `S⁰ ⟶ Δ[0]₊` (`ptUnitMap` of the non-basepoint). -/
def εOhom : 𝟙_ PointedSSet.{0} ⟶ plusO.obj (𝟙_ SSet.{0}) :=
  ptUnitMap (Y := plusO.obj (𝟙_ SSet.{0})) (optSome (𝟙_ SSet.{0}))

/-- `Δ[0]₊ ⟶ S⁰`. -/
def εOinvR : optS (𝟙_ SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right where
  app n := ↾fun o => match o with
    | none => (𝟙_ PointedSSet.{0}).point n
    | some _ => tensorUnitSimplex n
  naturality n m f := by
    ext o
    cases o with
    | none => exact (map_point (𝟙_ PointedSSet.{0}) f).symm
    | some _ => rfl

lemma εOhom_tus (n : SimplexCategoryᵒᵖ) : εOhom.right.app n (tensorUnitSimplex n) = some PUnit.unit :=
  (ptUnitMap_point (Y := plusO.obj (𝟙_ SSet.{0})) (optSome (𝟙_ SSet.{0})) n).trans rfl

lemma εOhom_pt (n : SimplexCategoryᵒᵖ) : εOhom.right.app n ((𝟙_ PointedSSet.{0}).point n) = none :=
  app_point εOhom n

/-- **`S⁰ ≅ Δ[0]₊`.** -/
def εOIso : 𝟙_ PointedSSet.{0} ≅ plusO.obj (𝟙_ SSet.{0}) where
  hom := εOhom
  inv := Under.homMk εOinvR (by ext n c; rfl)
  hom_inv_id := by
    apply Under.UnderMorphism.ext
    ext n s
    rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · change εOinvR.app n (εOhom.right.app n _) = _
      rw [εOhom_pt]
      rfl
    · change εOinvR.app n (εOhom.right.app n _) = _
      rw [εOhom_tus]
      rfl
  inv_hom_id := by
    apply Under.UnderMorphism.ext
    ext n o
    cases o with
    | none => exact εOhom_pt n
    | some u => exact εOhom_tus n

/-- **The strong monoidal structure of `plusO`.** -/
def plusOCore : plusO.CoreMonoidal where
  εIso := εOIso
  μIso := μOIso
  μIso_hom_natural_left f X' := by
    ext n a b
    cases a <;> cases b <;> exact rfl
  μIso_hom_natural_right X' f := by
    ext n a b
    cases a <;> cases b <;> exact rfl
  associativity X Y Z := by
    ext n a c
    induction a using smashMk_induction with
    | h a b =>
      cases a <;> cases b <;> cases c <;> exact rfl
  left_unitality X := by
    ext n s a
    rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · rw [smashMk_point_left]
      simp only [app_point]
    · change a = (plusO.map (λ_ X).hom).right.app n ((μO _ _).right.app n
        (smashMk (εOhom.right.app n _) a))
      rw [εOhom_tus]
      cases a <;> rfl
  right_unitality X := by
    ext n a s
    rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · rw [smashMk_point_right]
      simp only [app_point]
    · change a = (plusO.map (ρ_ X).hom).right.app n ((μO _ _).right.app n
        (smashMk a (εOhom.right.app n _)))
      rw [εOhom_tus]
      cases a <;> rfl

instance plusOMonoidal : plusO.Monoidal := plusOCore.toMonoidal

/-- **The strong monoidal structure of the actual `(-)₊`**, transported along `plus ≅ plusO`. -/
instance plusMonoidal : plus.Monoidal := Functor.Monoidal.transport plusIso.symm

end StableAdams.SmashingLocalization
