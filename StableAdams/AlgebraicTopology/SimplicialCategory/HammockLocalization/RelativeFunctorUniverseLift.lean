module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock functoriality across hom universes

For `C : Type (max u v)` with `Category.{v}` and `D : Type (max u v)` with `Category.{max u v}`
(the hammock simplicial categories of both live in `SSet.{max u v}`):

* `homMapX`, `homMapY`, `enrichedMapX`, `enrichedMapY`: the simplicial functors `H(C, W) ⇄ H(D, W')`
  of relative functors in both directions (same `RWord.map` as `HammockColumnNormalization.enrichedMap`);
* `LUp`, `LDown`: their coherent nerves `L(C, W) ⇄ L(D, W')`, and `LUp_LDown`, `LDown_LUp`: the
  composites are the ordinary `LocalizedFunctorJHomotopy.LMap` of the composite functors;
* **`ell_naturalX`**: `N(F) ≫ ℓ_{W'} = ℓ_W ≫ L F` strictly (mixed form of `LocalizedFunctorJHomotopy.ell_natural`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty SimplicialCategory EnrichedCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniverseLift

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

section Mixed

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type (max u v)} [Category.{max u v} D] {W' : MorphismProperty D} [W'.IsMultiplicative]

/-- `H(F)` on hom simplicial sets, from hom universe `v` to hom universe `max u v`. -/
def homMapX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (X Y : C) :
    hom W X Y ⟶ hom W' (F.obj X) (F.obj Y) where
  app n := TypeCat.ofHom fun w => RWord.map F hF w
  naturality n m f := by
    ext w
    exact (RWord.map_restrict F hF f.unop w).symm

/-- `H(G)` on hom simplicial sets, from hom universe `max u v` to hom universe `v`. -/
def homMapY (G : D ⥤ C) (hG : W' ≤ W.inverseImage G) (X Y : D) :
    hom W' X Y ⟶ hom W (G.obj X) (G.obj Y) where
  app n := TypeCat.ofHom fun w => RWord.map G hG w
  naturality n m f := by
    ext w
    exact (RWord.map_restrict G hG f.unop w).symm

/-- **The simplicial functor `H(C, W) ⥤ H(D, W')`** of a relative functor between relative categories
with different hom universes (`v` and `max u v`) and the same hammock universe `max u v`. -/
def enrichedMapX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) :
    EnrichedFunctor SSet.{max u v} (HCat W) (HCat W') where
  obj X := F.obj X
  map X Y := homMapX F hF X Y
  map_id X := by
    ext n w
    exact RWord.map_nil F hF (q := n.unop.len) X
  map_comp X Y Z := by
    ext n w
    exact RWord.map_comp F hF w.1 w.2

/-- **The simplicial functor `H(D, W') ⥤ H(C, W)`** (hom universe `max u v` to `v`). -/
def enrichedMapY (G : D ⥤ C) (hG : W' ≤ W.inverseImage G) :
    EnrichedFunctor SSet.{max u v} (HCat W') (HCat W) where
  obj X := G.obj X
  map X Y := homMapY G hG X Y
  map_id X := by
    ext n w
    exact RWord.map_nil G hG (q := n.unop.len) X
  map_comp X Y Z := by
    ext n w
    exact RWord.map_comp G hG w.1 w.2

lemma enrichedMapXY (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (G : D ⥤ C)
    (hG : W' ≤ W.inverseImage G) :
    (enrichedMapX F hF).comp SSet (enrichedMapY G hG) =
      enrichedMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    refine (Category.comp_id _).trans ?_
    ext n w
    exact (RWord.map_map F hF G hG w).symm

lemma enrichedMapYX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (G : D ⥤ C)
    (hG : W' ≤ W.inverseImage G) :
    (enrichedMapY G hG).comp SSet (enrichedMapX F hF) =
      enrichedMap (G ⋙ F) (fun _ _ _ h => hF _ (hG _ h)) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    refine (Category.comp_id _).trans ?_
    ext n w
    exact (RWord.map_map G hG F hF w).symm

/-- `L F : L(C, W) ⟶ L(D, W')` across hom universes. -/
abbrev LUp (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) :
    LocalizedFunctorJHomotopy.LL W ⟶ LocalizedFunctorJHomotopy.LL.{max u v, max u v} W' :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (enrichedMapX F hF))

/-- `L G : L(D, W') ⟶ L(C, W)` across hom universes. -/
abbrev LDown (G : D ⥤ C) (hG : W' ≤ W.inverseImage G) :
    LocalizedFunctorJHomotopy.LL.{max u v, max u v} W' ⟶ LocalizedFunctorJHomotopy.LL W :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (enrichedMapY G hG))

theorem LUp_LDown (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (G : D ⥤ C)
    (hG : W' ≤ W.inverseImage G) :
    LUp F hF ≫ LDown G hG = LocalizedFunctorJHomotopy.LMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) := by
  rw [← LocalizedFunctorJHomotopy.hcMap_comp', ← qMap_comp, enrichedMapXY]

theorem LDown_LUp (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (G : D ⥤ C)
    (hG : W' ≤ W.inverseImage G) :
    LDown G hG ≫ LUp F hF = LocalizedFunctorJHomotopy.LMap (G ⋙ F) (fun _ _ _ h => hF _ (hG _ h)) := by
  rw [← LocalizedFunctorJHomotopy.hcMap_comp', ← qMap_comp, enrichedMapYX]

/-- A relative functor sends a single forward column to the single forward column of the image
(across hom universes). -/
lemma wordMap_colWordX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (q : ℕ) {X Y : C}
    (f : X ⟶ Y) : wordMap F hF (colWord W q f) = colWord W' q (F.map f) := by
  unfold wordMap colWord
  refine (cast_single _ _ _).trans ?_
  erw [fwd_cast2]
  congr 2
  refine NatTrans.ext (funext fun i => ?_)
  erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- The vertex functor `H(C, W)_0 ⥤ H(D, W')_0` across hom universes. -/
def hFunX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) : HCat W ⥤ HCat W' where
  obj X := F.obj X
  map w := RWord.map F hF w
  map_id X := RWord.map_nil F hF (q := 0) X
  map_comp w w' := RWord.map_comp F hF w w'

lemma hFun_toH0X (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) {X Y : C} (f : X ⟶ Y) :
    (hFunX F hF).map ((toH0 W).map f) = (toH0 W').map (F.map f) := by
  apply Subtype.ext
  change norm (wordMap F hF (norm (singleFwd f))) = norm (singleFwd (F.map f))
  rw [norm_map_norm]
  exact congrArg HammockColumnNormalization.Hammock.norm (wordMap_colWordX F hF 0 f)

lemma eHomEquiv_homMapX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) {X Y : HCat W} (w : X ⟶ Y) :
    eHomEquiv SSet.{max u v} w ≫ homMapX F hF X Y =
      eHomEquiv SSet.{max u v} ((hFunX F hF).map w) := by
  apply (SSet.unitHomEquiv _).injective
  change RWord.map F hF (RWord.restrict _ w) = RWord.restrict _ (RWord.map F hF w)
  exact (RWord.map_restrict F hF _ w).symm

/-- `N(F) : N C ⟶ N D` across hom universes. -/
def nerveFX (F : C ⥤ D) : nerve C ⟶ nerve D where
  app _ := TypeCat.ofHom fun x => x ⋙ F
  naturality _ _ _ := rfl

/-- **The source square commutes strictly across hom universes**: `N(F) ≫ ℓ_{W'} = ℓ_W ≫ L F`. -/
theorem ell_naturalX (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) :
    nerveFX F ≫ LocalizedFunctorJHomotopy.ell W' = LocalizedFunctorJHomotopy.ell W ≫ LUp F hF := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  change (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain ((x ⋙ F) ⋙ toH0 W')) i j ≫ η.app _) ≫ 𝟙 _ =
    (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ toH0 W)) i j ≫ η.app _) ≫
      ProperModelDerivedPullback.Qo.map (homMapX F hF _ _)
  rw [Category.comp_id, Category.assoc, ← η.naturality]
  by_cases h : i.as ≤ j.as
  · rw [MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h]
    have key : ∀ {a b : C} (g : a ⟶ b),
        toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} ((toH0 W').map (F.map g)) =
          (toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} ((toH0 W).map g)) ≫ homMapX F hF a b := by
      intro a b g
      refine (congrArg (fun w => toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} w)
        (hFun_toH0X F hF g)).symm.trans ?_
      refine (congrArg (fun t => toUnit (sHom i j) ≫ t)
        (eHomEquiv_homMapX F hF ((toH0 W).map g))).symm.trans ?_
      exact (Category.assoc _ _ _).symm
    have e1 : (MappingComplexComponents.uliftChain ((x ⋙ F) ⋙ toH0 W')).map (homOfLE h) =
        (toH0 W').map (F.map (x.map (homOfLE (show i.as.down ≤ j.as.down from h)))) := rfl
    have e2 : (MappingComplexComponents.uliftChain (x ⋙ toH0 W)).map (homOfLE h) =
        (toH0 W).map (x.map (homOfLE (show i.as.down ≤ j.as.down from h))) := rfl
    rw [e1, e2]
    exact (congrArg (fun t => t ≫ η.app _) (key _)).trans (Category.assoc _ _ _)
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

end Mixed

end StableAdams.GammaSpaceHomotopyTheory.HammockUniverseLift
