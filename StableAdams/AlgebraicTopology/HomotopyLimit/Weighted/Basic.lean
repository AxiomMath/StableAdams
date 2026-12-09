module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.ProjectiveGenerators
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Aesop.Main
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weighted homotopy limits `hom_J(W, E)` and their lifting properties

For a weight `W : J ⥤ SSet` and a diagram `E : J ⥤ SSet` (same universe), `whom W E` is the
simplicial set whose `n`-simplices are the natural maps `W ⊗ Δ[n] ⟶ E`. The Bousfield–Kan homotopy
limit is the case `W = N(J/–)`: `(holim J).obj F = whom (overNerve J) (lift F)` definitionally
(`holim_eq_whom`).

* `wFrom`, `wTo`: natural maps `W ⊗ K ⟶ E` correspond to maps `K ⟶ whom W E` (`wFrom_wTo`,
  `wFrom_injective`), and `whomMap i E` is restriction `whom W' E ⟶ whom W E` along `i : W ⟶ W'`;
* `adj₂`: the objectwise two-variable adjunction between `(K, W) ↦ W ⊗ K` and
  `(K, E) ↦ ihom K ∘ E`;
* `llp_rlp_Jproj_pushoutProduct`: pushout-products of maps in `Jproj.rlp.llp` with monomorphisms
  of simplicial sets lie in `Jproj.rlp.llp` (via the objectwise pullback-hom);
* `whom_rlp_I`: if `i : W ⟶ W'` lies in `Jproj.rlp.llp` and `E` is objectwise Kan, restriction
  `whom W' E ⟶ whom W E` is a trivial fibration.
-/

noncomputable section

universe w v₁ u₁ t

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial SSet MonoidalCategory
  Opposite MonoidalClosed

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace Proj

variable {J : Type u₁} [Category.{v₁} J]

/-- **The weighted hom** `hom_J(W, E)`. -/
def whom (W E : J ⥤ SSet.{max u₁ v₁ w}) : SSet.{max u₁ v₁ w} where
  obj n := W ⋙ tensorRight (SSet.stdSimplex.obj n.unop) ⟶ E
  map f := TypeCat.ofHom fun η =>
    Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
      (SSet.stdSimplex.map f.unop)) ≫ η
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    change Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
      (SSet.stdSimplex.map (𝟙 n.unop))) ≫ η = η
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Functor.whiskerLeft_id', Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    change Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
      (SSet.stdSimplex.map (g.unop ≫ f.unop))) ≫ η = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Functor.whiskerLeft_comp, Category.assoc]
    rfl

lemma holim_eq_whom (F : J ⥤ SSet.{w}) :
    (holim J).obj F = whom.{w} (overNerve.{w} J) (lift F) := rfl

/-- `W ⊗ K`. -/
abbrev wt (W : J ⥤ SSet.{max u₁ v₁ w}) (K : SSet.{max u₁ v₁ w}) : J ⥤ SSet.{max u₁ v₁ w} :=
  W ⋙ tensorRight K

/-- For `x : K_n`, the map `W ⊗ Δ[n] ⟶ W ⊗ K`. -/
def wcylOf (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {n : SimplexCategory}
    (x : K.obj (op n)) : wt.{w} W (SSet.stdSimplex.obj n) ⟶ wt.{w} W K where
  app j := W.obj j ◁ yonedaEquiv.symm x
  naturality _ _ _ := (whisker_exchange _ _).symm

/-- `W ⊗ K ⟶ W ⊗ L` for `k : K ⟶ L`. -/
def wtMap (W : J ⥤ SSet.{max u₁ v₁ w}) {K L : SSet.{max u₁ v₁ w}} (k : K ⟶ L) :
    wt.{w} W K ⟶ wt.{w} W L where
  app j := W.obj j ◁ k
  naturality _ _ _ := (whisker_exchange _ _).symm

lemma wcylOf_map (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : K.obj (op n)) :
    Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map (SSet.stdSimplex.map f)) ≫
      wcylOf.{w} W x = wcylOf W (K.map f.op x) := by
  ext j : 2
  change (_ ◁ SSet.stdSimplex.map f) ≫ (_ ◁ yonedaEquiv.symm x) = _ ◁ yonedaEquiv.symm (K.map f.op x)
  rw [← MonoidalCategory.whiskerLeft_comp, yonedaEquiv_symm_naturality_left]

lemma wcylOf_wtMap (W : J ⥤ SSet.{max u₁ v₁ w}) {K L : SSet.{max u₁ v₁ w}} (k : K ⟶ L)
    {n : SimplexCategory} (x : K.obj (op n)) :
    wcylOf.{w} W x ≫ wtMap W k = wcylOf W (k.app _ x) := by
  ext j : 2
  change (_ ◁ yonedaEquiv.symm x) ≫ (_ ◁ k) = _ ◁ yonedaEquiv.symm (k.app _ x)
  rw [← MonoidalCategory.whiskerLeft_comp, yonedaEquiv_symm_comp]

/-- From a natural map `W ⊗ K ⟶ E` to a map `K ⟶ whom W E`. -/
def wFrom (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {E : J ⥤ SSet.{max u₁ v₁ w}}
    (φ : wt.{w} W K ⟶ E) : K ⟶ whom W E where
  app n := TypeCat.ofHom fun x => wcylOf W x ≫ φ
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change wcylOf W (K.map f x) ≫ φ = Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
      (SSet.stdSimplex.map f.unop)) ≫ wcylOf W x ≫ φ
    rw [← Category.assoc, wcylOf_map]
    rfl

/-- The identity simplex. -/
abbrev idS (n : SimplexCategory) : (SSet.stdSimplex.{t}.obj n).obj (op n) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n)

lemma wcylOf_idS (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {n : SimplexCategory}
    (x : K.obj (op n)) (j : J) (σ : (W.obj j).obj (op n)) :
    ((wcylOf.{w} W x).app j).app (op n)
        (Prod.mk σ (idS.{max u₁ v₁ w} n) : ((wt.{w} W (SSet.stdSimplex.obj n)).obj j).obj (op n)) =
      (Prod.mk σ x : ((wt.{w} W K).obj j).obj (op n)) := by
  change (σ, (yonedaEquiv.symm x).app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n))) = (σ, x)
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  simp

lemma wFrom_injective (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}}
    {E : J ⥤ SSet.{max u₁ v₁ w}} {φ ψ : wt.{w} W K ⟶ E} (h : wFrom W φ = wFrom W ψ) : φ = ψ := by
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨n⟩ := n
  obtain ⟨σ, x⟩ := y
  have h' := congrArg (fun η : wt.{w} W (SSet.stdSimplex.obj n) ⟶ E =>
    (η.app j).app (op n) (Prod.mk σ (idS.{max u₁ v₁ w} n) :
      ((wt.{w} W (SSet.stdSimplex.obj n)).obj j).obj (op n)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) x)
  have e := wcylOf_idS.{w} W x j σ
  calc ((φ.app j).app (op n)) (σ, x)
      = ((φ.app j).app (op n)) (((wcylOf.{w} W x).app j).app (op n)
          (Prod.mk σ (idS.{max u₁ v₁ w} n) : ((wt.{w} W (SSet.stdSimplex.obj n)).obj j).obj (op n))) := by
        rw [e]
    _ = ((ψ.app j).app (op n)) (((wcylOf.{w} W x).app j).app (op n)
          (Prod.mk σ (idS.{max u₁ v₁ w} n) : ((wt.{w} W (SSet.stdSimplex.obj n)).obj j).obj (op n))) := h'
    _ = ((ψ.app j).app (op n)) (σ, x) := by rw [e]

/-- The value of `g : K ⟶ whom W E` on `(σ, x)`. -/
def wToVal (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {E : J ⥤ SSet.{max u₁ v₁ w}}
    (g : K ⟶ whom W E) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (W.obj j).obj n) (x : K.obj n) :
    (E.obj j).obj n :=
  (((g.app n x : wt.{w} W (SSet.stdSimplex.obj n.unop) ⟶ E).app j).app n
    (Prod.mk σ (idS.{max u₁ v₁ w} n.unop) : ((wt.{w} W (SSet.stdSimplex.obj n.unop)).obj j).obj n))

lemma wg_app_map (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {E : J ⥤ SSet.{max u₁ v₁ w}}
    (g : K ⟶ whom W E) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : K.obj n) :
    (g.app m (K.map f x) : wt.{w} W (SSet.stdSimplex.obj m.unop) ⟶ E) =
      Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
        (SSet.stdSimplex.map f.unop)) ≫ (g.app n x : wt.{w} W (SSet.stdSimplex.obj n.unop) ⟶ E) :=
  ConcreteCategory.congr_hom (g.naturality f) x

lemma idS_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (SSet.stdSimplex.{t}.map f.unop).app m (idS.{t} m.unop) =
      (SSet.stdSimplex.{t}.obj n.unop).map f (idS.{t} n.unop) := by
  apply SSet.stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ f.unop = f.unop ≫ 𝟙 _
  simp

/-- From a map `K ⟶ whom W E` to a natural map `W ⊗ K ⟶ E`. -/
def wTo (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {E : J ⥤ SSet.{max u₁ v₁ w}}
    (g : K ⟶ whom W E) : wt.{w} W K ⟶ E where
  app j :=
    { app := fun n => TypeCat.ofHom fun y => wToVal W g j y.1 y.2
      naturality := fun n m f => ConcreteCategory.hom_ext _ _ fun y => by
        obtain ⟨σ, x⟩ := y
        change wToVal W g j ((W.obj j).map f σ) (K.map f x) = (E.obj j).map f (wToVal W g j σ x)
        unfold wToVal
        rw [wg_app_map W g f x]
        have h := ConcreteCategory.congr_hom
          (((g.app n x : wt.{w} W (SSet.stdSimplex.obj n.unop) ⟶ E).app j).naturality f)
          (Prod.mk σ (idS.{max u₁ v₁ w} n.unop) :
            ((wt.{w} W (SSet.stdSimplex.obj n.unop)).obj j).obj n)
        refine Eq.trans ?_ h
        change (((g.app n x : wt.{w} W (SSet.stdSimplex.obj n.unop) ⟶ E).app j).app m)
            (Prod.mk ((W.obj j).map f σ)
              ((SSet.stdSimplex.map f.unop).app m (idS.{max u₁ v₁ w} m.unop))) = _
        rw [idS_map]
        rfl }
  naturality j j' a := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app ((g.app n y.2 : wt.{w} W (SSet.stdSimplex.obj n.unop) ⟶ E).naturality a) n)
      (Prod.mk y.1 (idS.{max u₁ v₁ w} n.unop) :
        ((wt.{w} W (SSet.stdSimplex.obj n.unop)).obj j).obj n))

lemma wFrom_wTo (W : J ⥤ SSet.{max u₁ v₁ w}) {K : SSet.{max u₁ v₁ w}} {E : J ⥤ SSet.{max u₁ v₁ w}}
    (g : K ⟶ whom W E) : wFrom W (wTo W g) = g := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨n⟩ := n
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun m =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨σ, t⟩ := y
  change wToVal W g j σ ((yonedaEquiv.symm x).app m t) = ((((g.app (op n)) x :
    wt.{w} W (SSet.stdSimplex.obj n) ⟶ E).app j).app m) (σ, t)
  have hx : (yonedaEquiv.symm x).app m t = K.map (SSet.stdSimplex.objEquiv t).op x := by
    rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
  rw [hx]
  unfold wToVal
  rw [wg_app_map W g (SSet.stdSimplex.objEquiv t).op x]
  change ((g.app (op n) x : wt.{w} W (SSet.stdSimplex.obj n) ⟶ E).app j).app m
      (Prod.mk σ ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t)).app m
        (idS.{max u₁ v₁ w} m.unop))) =
    ((g.app (op n) x : wt.{w} W (SSet.stdSimplex.obj n) ⟶ E).app j).app m (Prod.mk σ t)
  congr 2
  apply SSet.stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ SSet.stdSimplex.objEquiv t = SSet.stdSimplex.objEquiv t
  rw [Category.id_comp]

lemma wFrom_comp_left (W : J ⥤ SSet.{max u₁ v₁ w}) {K L : SSet.{max u₁ v₁ w}}
    {E : J ⥤ SSet.{max u₁ v₁ w}} (k : K ⟶ L) (φ : wt.{w} W L ⟶ E) :
    k ≫ wFrom W φ = wFrom W (wtMap W k ≫ φ) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change wcylOf W (k.app n x) ≫ φ = wcylOf W x ≫ wtMap W k ≫ φ
  rw [← Category.assoc, wcylOf_wtMap]

/-- Restriction `whom W' E ⟶ whom W E` along `i : W ⟶ W'`. -/
def whomMap {W W' : J ⥤ SSet.{max u₁ v₁ w}} (i : W ⟶ W') (E : J ⥤ SSet.{max u₁ v₁ w}) :
    whom W' E ⟶ whom W E where
  app n := TypeCat.ofHom fun η => Functor.whiskerRight i (tensorRight _) ≫ η
  naturality n m f := ConcreteCategory.hom_ext _ _ fun η => by
    change (Functor.whiskerRight i (tensorRight _) ≫ Functor.whiskerLeft W'
        ((curriedTensor SSet.{max u₁ v₁ w}).flip.map (SSet.stdSimplex.map f.unop))) ≫
        (η : W' ⋙ tensorRight (SSet.stdSimplex.obj n.unop) ⟶ E) =
      (Functor.whiskerLeft W ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
        (SSet.stdSimplex.map f.unop)) ≫ Functor.whiskerRight i (tensorRight _)) ≫ η
    congr 1

lemma wFrom_whomMap {W W' : J ⥤ SSet.{max u₁ v₁ w}} (i : W ⟶ W') {K : SSet.{max u₁ v₁ w}}
    {E : J ⥤ SSet.{max u₁ v₁ w}} (φ : wt.{w} W' K ⟶ E) :
    wFrom W' φ ≫ whomMap i E = wFrom W (Functor.whiskerRight i (tensorRight K) ≫ φ) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change Functor.whiskerRight i (tensorRight _) ≫ wcylOf W' x ≫ φ = wcylOf W x ≫ _ ≫ φ
  rw [← Category.assoc, ← Category.assoc]
  congr 1

end Proj

end HoLim

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace Proj

variable {J : Type u₁} [Category.{v₁} J]

/-- `(K, W) ↦ W ⊗ K`. -/
abbrev F₂ : SSet.{max u₁ v₁ w} ⥤ (J ⥤ SSet.{max u₁ v₁ w}) ⥤ (J ⥤ SSet.{max u₁ v₁ w}) :=
  (curriedTensor SSet.{max u₁ v₁ w}).flip ⋙ Functor.whiskeringRight J _ _

/-- `(K, E) ↦ ihom K ∘ E`. -/
abbrev G₂ : SSet.{max u₁ v₁ w}ᵒᵖ ⥤ (J ⥤ SSet.{max u₁ v₁ w}) ⥤ (J ⥤ SSet.{max u₁ v₁ w}) :=
  MonoidalClosed.internalHom ⋙ Functor.whiskeringRight J _ _

/-- `X ⊗ K ⊣ ihom K`, for the right tensor. -/
def adjR (K : SSet.{max u₁ v₁ w}) :
    (curriedTensor SSet.{max u₁ v₁ w}).flip.obj K ⊣ MonoidalClosed.internalHom.obj (op K) :=
  (ihom.adjunction K).ofNatIsoLeft (NatIso.ofComponents (fun X => β_ K X) (by
    intro X Y f
    exact (BraidedCategory.braiding_naturality_right K f)))

/-- **The flipped two-variable adjunction** `X ⊗ K ⊣₂ ihom K` in `SSet`. -/
def adjFlip₂ : (curriedTensor SSet.{max u₁ v₁ w}).flip ⊣₂ MonoidalClosed.internalHom where
  adj K := adjR.{w, v₁, u₁} K
  unit_whiskerRight_map {K L} f := by
    ext X : 2
    simp only [adjR, Adjunction.ofNatIsoLeft, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatIso.ofComponents_hom_app, internalHom_obj]
    change (ihom.coev K).app X ≫ (ihom K).map (β_ K X).hom ≫ (ihom K).map (X ◁ f) =
      (ihom.coev L).app X ≫ (ihom L).map (β_ L X).hom ≫ (pre f).app (X ⊗ L)
    rw [← Functor.map_comp, ← BraidedCategory.braiding_naturality_left, Functor.map_comp]
    have h := (pre f).naturality (β_ L X).hom
    rw [h, ← Category.assoc ((ihom.coev L).app X), coev_app_comp_pre_app, Category.assoc]

lemma adjR_whisker_homEquiv_app (K : SSet.{max u₁ v₁ w}) (W E : J ⥤ SSet.{max u₁ v₁ w})
    (g : ((F₂.{w} (J := J)).obj K).obj W ⟶ E) (j : J) :
    (((adjR.{w, v₁, u₁} K).whiskerRight J).homEquiv W E g).app j =
      (adjR.{w, v₁, u₁} K).homEquiv (W.obj j) (E.obj j) (g.app j) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp [Adjunction.whiskerRight]

/-- **The objectwise two-variable adjunction** `W ⊗ K ⊣₂ ihom K ∘ E`. -/
def adj₂ : F₂.{w} (J := J) ⊣₂ G₂.{w} (J := J) :=
  ParametrizedAdjunction.mk' (fun K => (adjR.{w, v₁, u₁} K).whiskerRight J) (by
    intro K L k W E g
    refine NatTrans.ext (funext fun j => ?_)
    rw [NatTrans.comp_app, adjR_whisker_homEquiv_app, adjR_whisker_homEquiv_app]
    exact adjFlip₂.{w, v₁, u₁}.homEquiv_naturality_one k (g.app j))

/-- The objectwise pullback-hom at `j`, as a pullback-hom of simplicial sets. -/
def ppAt {K L : SSet.{max u₁ v₁ w}} (k : K ⟶ L) {X Y : J ⥤ SSet.{max u₁ v₁ w}} (p : X ⟶ Y)
    (sq : (G₂.{w} (J := J)).PullbackObjObj k p) (j : J) :
    (MonoidalClosed.internalHom (C := SSet.{max u₁ v₁ w})).PullbackObjObj k (p.app j) where
  pt := sq.pt.obj j
  fst := sq.fst.app j
  snd := sq.snd.app j
  isPullback := sq.isPullback.map ((evaluation J SSet.{max u₁ v₁ w}).obj j)
  π := sq.π.app j
  π_fst := NatTrans.congr_app sq.π_fst j
  π_snd := NatTrans.congr_app sq.π_snd j

/-- **Pushout-products with monomorphisms preserve `Jproj.rlp.llp`.** -/
lemma llp_rlp_Jproj_pushoutProduct {W W' : J ⥤ SSet.{max u₁ v₁ w}} (i : W ⟶ W')
    (hi : (Jproj.{w} J).rlp.llp i) {K L : SSet.{max u₁ v₁ w}} (k : K ⟶ L) [Mono k]
    (sq : (F₂.{w} (J := J)).PushoutObjObj k i) : (Jproj.{w} J).rlp.llp sq.ι := by
  intro X Y p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback (G₂.{w} (J := J)) k p
  rw [adj₂.hasLiftingProperty_iff sq sq₁₃]
  apply hi
  rw [rlp_Jproj_iff]
  intro j
  have : Fibration (p.app j) := (modelCategoryQuillen.fibration_iff _).2 ((rlp_Jproj_iff p).1 hp j)
  exact (modelCategoryQuillen.fibration_iff _).1 (fibration_pullbackObjObjπ (ppAt k p sq₁₃ j))

/-- The terminal diagram. -/
abbrev termD (J : Type u₁) [Category.{v₁} J] : J ⥤ SSet.{max u₁ v₁ w} :=
  (Functor.const J).obj (⊤_ SSet.{max u₁ v₁ w})

/-- The map to the terminal diagram. -/
def toTermD (E : J ⥤ SSet.{max u₁ v₁ w}) : E ⟶ termD.{w} J where
  app j := terminal.from _

lemma toTermD_ext {E : J ⥤ SSet.{max u₁ v₁ w}} (f g : E ⟶ termD.{w} J) : f = g :=
  NatTrans.ext (funext fun _ => terminal.hom_ext _ _)

lemma rlp_Jproj_toTermD (E : J ⥤ SSet.{max u₁ v₁ w}) (hE : ∀ j, KanComplex (E.obj j)) :
    (Jproj.{w} J).rlp (toTermD E) := by
  rw [rlp_Jproj_iff]
  intro j
  exact (modelCategoryQuillen.fibration_iff _).1 ((isFibrant_iff (E.obj j)).1 (hE j))

/-- **Restriction of weighted homs along `Jproj.rlp.llp` is a trivial fibration**, for
objectwise Kan diagrams. -/
theorem whom_rlp_I {W W' : J ⥤ SSet.{max u₁ v₁ w}} (i : W ⟶ W') (hi : (Jproj.{w} J).rlp.llp i)
    (E : J ⥤ SSet.{max u₁ v₁ w}) (hE : ∀ j, KanComplex (E.obj j)) : I.rlp (whomMap i E) := by
  intro A B b hb
  obtain ⟨n⟩ := hb
  refine ⟨fun {f g} csq => ?_⟩
  haveI : HasPushout (((F₂.{w} (J := J)).map
      (∂Δ[n] : (Δ[n] : SSet.{max u₁ v₁ w}).Subcomplex).ι).app W) (((F₂.{w} (J := J)).obj _).map i) :=
    (inferInstance : HasPushouts (J ⥤ SSet.{max u₁ v₁ w})).has_colimit _
  let sq := Functor.PushoutObjObj.ofHasPushout (F₂.{w} (J := J))
    (∂Δ[n] : (Δ[n] : SSet.{max u₁ v₁ w}).Subcomplex).ι i
  have hcompat : wtMap W (∂Δ[n] : (Δ[n] : SSet.{max u₁ v₁ w}).Subcomplex).ι ≫ wTo W g =
      Functor.whiskerRight i (tensorRight _) ≫ wTo W' f := by
    apply wFrom_injective W
    rw [← wFrom_comp_left, ← wFrom_whomMap, wFrom_wTo, wFrom_wTo]
    exact csq.w.symm
  let d : sq.pt ⟶ E := pushout.desc (wTo W g) (wTo W' f) hcompat
  have hl := llp_rlp_Jproj_pushoutProduct i hi
    (∂Δ[n] : (Δ[n] : SSet.{max u₁ v₁ w}).Subcomplex).ι sq _ (rlp_Jproj_toTermD E hE)
  have csq' : CommSq d sq.ι (toTermD E) (toTermD _) := ⟨toTermD_ext _ _⟩
  let L := csq'.lift
  have hinl : sq.inl ≫ sq.ι ≫ L = wTo W g := by
    rw [csq'.fac_left]
    exact pushout.inl_desc _ _ _
  have hinr : sq.inr ≫ sq.ι ≫ L = wTo W' f := by
    rw [csq'.fac_left]
    exact pushout.inr_desc _ _ _
  refine ⟨⟨{ l := wFrom W' L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [wFrom_comp_left]
    have e : wtMap W' (∂Δ[n] : (Δ[n] : SSet.{max u₁ v₁ w}).Subcomplex).ι ≫ L = wTo W' f := by
      rw [← hinr, ← Category.assoc, sq.inr_ι]
      rfl
    rw [e, wFrom_wTo]
  · rw [wFrom_whomMap]
    have e : Functor.whiskerRight i (tensorRight _) ≫ L = wTo W g := by
      rw [← hinl, ← Category.assoc, sq.inl_ι]
      rfl
    rw [e, wFrom_wTo]

end Proj

end HoLim

end StableAdams.EtaleHomotopyType
