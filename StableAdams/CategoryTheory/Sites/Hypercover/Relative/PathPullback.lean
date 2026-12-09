module

public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.HomRestriction
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.RepresentingObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The path pullback of two morphisms of simplicial objects

Let `D` have finite limits and let `f g : B ⟶ L` be morphisms of simplicial objects of `D`. For an
object `X` write `T(X) = T ⋙ Mor(X, -)` for the simplicial set of `X`-points. The *path pullback*
`W = B ×_{L^{∂Δ[1]}} L^{Δ[1]}` is the simplicial object whose `X`-points in degree `n` are pairs

`(b : Δ[n] ⟶ B(X), h : Δ[n] ⊗ Δ[1] ⟶ L(X))` with `h ∘ ι₀ = f ∘ b`, `h ∘ ι₁ = g ∘ b`

(`pathPullback`). Degree by degree it is the pullback `B_n ×_{Hom(Δ[n] ⊗ ∂Δ[1], L)₀} Hom(Δ[n] ⊗ Δ[1], L)₀`
of chosen `Hom` objects (Stacks 017L). It comes with `pathπ : W ⟶ B` and the universal homotopy
`pathHomotopy : PHomotopy (pathπ ≫ f) (pathπ ≫ g)`. A `PHomotopy` is a family
`H_t : W_m ⟶ L_m` indexed by the `m`-simplices `t` of `Δ[1]` (a `Functor.HomObj W L Δ[1]`), equal
to the two maps at the constant simplices.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

namespace PathPullback

variable {D : Type u} [Category.{v} D]

/-- The simplicial set of `X`-points of `T`. -/
abbrev pt (T : SimplicialObject D) (X : D) : SSet.{v} := T ⋙ coyoneda.obj (op X)

/-- The map of `X`-points induced by `φ`. -/
abbrev ptMap {T T' : SimplicialObject D} (φ : T ⟶ T') (X : D) : pt T X ⟶ pt T' X :=
  Functor.whiskerRight φ (coyoneda.obj (op X))

/-- The presheaf `X ↦ (A ⟶ T(X))`. -/
abbrev ptsP (T : SimplicialObject D) (A : SSet.{v}) : Dᵒᵖ ⥤ Type v :=
  coyoneda ⋙ (Functor.whiskeringLeft SimplexCategoryᵒᵖ D (Type v)).obj T ⋙ coyoneda.obj (op A)

/-- A *homotopy* from `f` to `g`: a family `H_t : W_m ⟶ L_m` over the simplices of `Δ[1]`,
equal to `f` and `g` at the two constant simplices. -/
structure PHomotopy {W L : SimplicialObject D} (f g : W ⟶ L) where
  /-- The family. -/
  H : Functor.HomObj W L Δ[1]
  h₀ : ∀ m : ℕ, H.app (op ⦋m⦌) (SSet.stdSimplex.const 1 0 (op ⦋m⦌)) = f.app (op ⦋m⦌)
  h₁ : ∀ m : ℕ, H.app (op ⦋m⦌) (SSet.stdSimplex.const 1 1 (op ⦋m⦌)) = g.app (op ⦋m⦌)

/-- Precomposition of a homotopy. -/
def PHomotopy.precomp {W W' L : SimplicialObject D} {f g : W ⟶ L} (Hh : PHomotopy f g)
    (p : W' ⟶ W) : PHomotopy (p ≫ f) (p ≫ g) where
  H := (Functor.HomObj.ofNatTrans p).comp Hh.H
  h₀ m := by
    change p.app _ ≫ Hh.H.app _ _ = _
    rw [Hh.h₀]
    rfl
  h₁ m := by
    change p.app _ ≫ Hh.H.app _ _ = _
    rw [Hh.h₁]
    rfl

section

variable [HasFiniteLimits D] {B L : SimplicialObject D} (f g : B ⟶ L)

open SSetBd HomRestriction

omit [HasFiniteLimits D] in
lemma pre_ptMap {T T' : SimplicialObject D} (φ : T ⟶ T') {X Y : Dᵒᵖ} (u : X ⟶ Y) :
    Functor.whiskerLeft T (coyoneda.map u) ≫ ptMap φ Y.unop =
      ptMap φ X.unop ≫ Functor.whiskerLeft T' (coyoneda.map u) := by
  ext m x
  change (u.unop ≫ x) ≫ φ.app m = u.unop ≫ (x ≫ φ.app m)
  exact Category.assoc _ _ _

/-- `b ↦ (b ▷ ∂Δ[1]) ≫ (f, g)`. -/
def αP (A : SSet.{v}) : ptsP B A ⟶ ptsP L (A ⊗ (∂Δ[1] : SSet.{v})) where
  app X := TypeCat.ofHom fun b => (b ▷ _) ≫ bdPair (ptMap f X.unop) (ptMap g X.unop)
  naturality X Y u := by
    ext b
    change ((b ≫ Functor.whiskerLeft B (coyoneda.map u)) ▷ _) ≫
        bdPair (ptMap f Y.unop) (ptMap g Y.unop) =
      ((b ▷ _) ≫ bdPair (ptMap f X.unop) (ptMap g X.unop)) ≫ Functor.whiskerLeft L (coyoneda.map u)
    rw [comp_whiskerRight, Category.assoc, whiskerRight_bdPair, Category.assoc, bdPair_comp,
      whiskerRight_bdPair, pre_ptMap, pre_ptMap, whiskerRight_bdPair]

/-- `h ↦ (A ◁ ∂Δ[1].ι) ≫ h`. -/
def βP (A : SSet.{v}) : ptsP L (A ⊗ Δ[1]) ⟶ ptsP L (A ⊗ (∂Δ[1] : SSet.{v})) where
  app X := TypeCat.ofHom fun h => (A ◁ (SSet.boundary.{v} 1).ι) ≫ h
  naturality X Y u := by
    ext h
    exact (Category.assoc _ _ _).symm

instance mono_whisker_bd (A : SSet.{v}) : Mono (A ◁ (SSet.boundary.{v} 1).ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨a, t⟩ ⟨a', t'⟩ h
  have h' : (a, t.1) = (a', t'.1) := h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (Subtype.ext h'.2)

instance (n : SimplexCategory) :
    SSet.Finite (SSet.stdSimplex.obj n ⊗ (∂Δ[1] : SSet.{v})) :=
  SSet.finite_of_mono (SSet.stdSimplex.obj n ◁ (SSet.boundary.{v} 1).ι)

/-- The representing datum `B_n`. -/
def r₁ (x : SimplexCategoryᵒᵖ) :
    (ptsP B (SSet.stdSimplex.obj x.unop)).RepresentableBy (B.obj x) :=
  representableByStdSimplex B x.unop.len

/-- The representing datum `Hom(Δ[n] ⊗ Δ[1], L)₀`. -/
def r₂ (x : SimplexCategoryᵒᵖ) :
    (ptsP L (SSet.stdSimplex.obj x.unop ⊗ Δ[1])).RepresentableBy
      ((homObj (SSet.stdSimplex.obj x.unop ⊗ Δ[1]) L).obj (op ⦋0⦌)) :=
  representableByAppZero _ L _ (homObjIsHom _ L)

/-- The representing datum `Hom(Δ[n] ⊗ ∂Δ[1], L)₀`. -/
def r₃ (x : SimplexCategoryᵒᵖ) :
    (ptsP L (SSet.stdSimplex.obj x.unop ⊗ (∂Δ[1] : SSet.{v}))).RepresentableBy
      ((homObj (SSet.stdSimplex.obj x.unop ⊗ (∂Δ[1] : SSet.{v})) L).obj (op ⦋0⦌)) :=
  representableByAppZero _ L _ (homObjIsHom _ L)

/-- The degree-`n` points functor of the path pullback. -/
abbrev GP (x : SimplexCategoryᵒᵖ) : Dᵒᵖ ⥤ Type v :=
  pbFun (αP f g (SSet.stdSimplex.obj x.unop)) (βP (L := L) (SSet.stdSimplex.obj x.unop))

/-- The degree-`n` term of the path pullback. -/
abbrev Wobj (x : SimplexCategoryᵒᵖ) : D :=
  pullback (repMap (αP f g (SSet.stdSimplex.obj x.unop)) (r₁ x) (r₃ x))
    (repMap (βP (L := L) (SSet.stdSimplex.obj x.unop)) (r₂ x) (r₃ x))

/-- Its representing datum. -/
def rW (x : SimplexCategoryᵒᵖ) : (GP f g x).RepresentableBy (Wobj f g x) :=
  pbRep _ _ (r₁ x) (r₂ x) (r₃ x)

/-- Precomposition with `Δ[θ]`. -/
def precomp {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) : GP f g x ⟶ GP f g y where
  app X := TypeCat.ofHom fun p => ⟨(SSet.stdSimplex.map θ.unop ≫ p.1.1,
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ p.1.2), by
    change ((SSet.stdSimplex.map θ.unop ≫ p.1.1) ▷ _) ≫ bdPair (ptMap f X.unop) (ptMap g X.unop) =
      (_ ◁ (SSet.boundary.{v} 1).ι) ≫ (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ p.1.2
    have hp : (p.1.1 ▷ _) ≫ bdPair (ptMap f X.unop) (ptMap g X.unop) =
        (_ ◁ (SSet.boundary.{v} 1).ι) ≫ p.1.2 := p.2
    rw [comp_whiskerRight, Category.assoc, hp, ← Category.assoc, ← Category.assoc,
      whisker_exchange]⟩
  naturality X Y u := by
    ext p
    apply Subtype.ext
    apply Prod.ext
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).symm

@[simp]
lemma precomp_app_fst {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) {X : Dᵒᵖ} (p : (GP f g x).obj X) :
    ((precomp f g θ).app X p).1.1 = SSet.stdSimplex.map θ.unop ≫ p.1.1 := rfl

@[simp]
lemma precomp_app_snd {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) {X : Dᵒᵖ} (p : (GP f g x).obj X) :
    ((precomp f g θ).app X p).1.2 = (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ p.1.2 := rfl

lemma precomp_id (x : SimplexCategoryᵒᵖ) : precomp f g (𝟙 x) = 𝟙 _ := by
  ext X p
  apply Subtype.ext
  apply Prod.ext
  · change SSet.stdSimplex.map (𝟙 x.unop) ≫ p.1.1 = p.1.1
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  · change (SSet.stdSimplex.map (𝟙 x.unop) ▷ Δ[1]) ≫ p.1.2 = p.1.2
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]

lemma precomp_comp {x y z : SimplexCategoryᵒᵖ} (θ : x ⟶ y) (θ' : y ⟶ z) :
    precomp f g (θ ≫ θ') = precomp f g θ ≫ precomp f g θ' := by
  ext X p
  apply Subtype.ext
  apply Prod.ext
  · change SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ≫ p.1.1 =
      SSet.stdSimplex.map θ'.unop ≫ SSet.stdSimplex.map θ.unop ≫ p.1.1
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
  · change (SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ▷ Δ[1]) ≫ p.1.2 =
      (SSet.stdSimplex.map θ'.unop ▷ Δ[1]) ≫ (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ p.1.2
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- **The path pullback** `B ×_{L^{∂Δ[1]}} L^{Δ[1]}`. -/
abbrev pathPullback : SimplicialObject D where
  obj x := Wobj f g x
  map θ := repMap (precomp f g θ) (rW f g _) (rW f g _)
  map_id x := by
    rw [precomp_id]
    exact repMap_id _
  map_comp θ θ' := by
    rw [precomp_comp, repMap_comp]

lemma rW_map_id {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) :
    (rW f g y).homEquiv ((pathPullback f g).map θ) =
      (precomp f g θ).app _ ((rW f g x).homEquiv (𝟙 _)) := by
  have := repMap_homEquiv (precomp f g θ) (rW f g x) (rW f g y) (𝟙 _)
  rw [Category.id_comp] at this
  exact this

/-- The tautological simplex `id ∈ Δ[n]_n`. -/
abbrev taut (x : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj x.unop).obj x :=
  SSet.stdSimplex.objEquiv.symm (𝟙 x.unop)

lemma homEquiv_eq_map {x : SimplexCategoryᵒᵖ} {X : D} (u : X ⟶ Wobj f g x) :
    (rW f g x).homEquiv u = (GP f g x).map u.op ((rW f g x).homEquiv (𝟙 _)) := by
  rw [← (rW f g x).homEquiv_comp, Category.comp_id]

omit [HasFiniteLimits D] in
lemma r₁_homEquiv {x : SimplexCategoryᵒᵖ} {X : D} (v : X ⟶ B.obj x) :
    (r₁ (B := B) x).homEquiv v = (SSet.yonedaEquiv (X := pt B X) (n := x.unop)).symm v := rfl

omit [HasFiniteLimits D] in
lemma r₁_map {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) {X : D} (v : X ⟶ B.obj x) :
    (r₁ (B := B) y).homEquiv (v ≫ B.map θ) =
      SSet.stdSimplex.map θ.unop ≫ (r₁ (B := B) x).homEquiv v := by
  rw [r₁_homEquiv, r₁_homEquiv, SSet.yonedaEquiv_symm_naturality_left]
  rfl

/-- **The projection `W ⟶ B`.** -/
def pathπ : pathPullback f g ⟶ B where
  app x := pullback.fst _ _
  naturality x y θ := by
    apply (r₁ (B := B) y).homEquiv.injective
    change (r₁ (B := B) y).homEquiv ((pathPullback f g).map θ ≫ pullback.fst _ _) =
      (r₁ (B := B) y).homEquiv (pullback.fst _ _ ≫ B.map θ)
    have h1 : (r₁ (B := B) y).homEquiv ((pathPullback f g).map θ ≫ pullback.fst _ _) =
        ((rW f g y).homEquiv ((pathPullback f g).map θ)).1.1 := rfl
    rw [h1, rW_map_id, precomp_app_fst]
    rw [r₁_map]
    exact congrArg (SSet.stdSimplex.map θ.unop ≫ ·)
      ((congrArg (r₁ (B := B) x).homEquiv (Category.id_comp (pullback.fst _ _))))

/-- The universal homotopy, componentwise. -/
def Happ (x : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj x) : Wobj f g x ⟶ L.obj x :=
  ((rW f g x).homEquiv (𝟙 _)).1.2.app x (taut x, t)

lemma comp_Happ {x : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{v}).obj x) {X : D}
    (u : X ⟶ Wobj f g x) : u ≫ Happ f g x t = ((rW f g x).homEquiv u).1.2.app x (taut x, t) := by
  rw [homEquiv_eq_map]
  rfl

lemma taut_map {x y : SimplexCategoryᵒᵖ} (φ : x ⟶ y) :
    (SSet.stdSimplex.map φ.unop).app y (taut y) = (SSet.stdSimplex.obj x.unop).map φ (taut x) := by
  rw [taut, taut, ← SSet.stdSimplex.objEquiv_symm_comp, SSet.stdSimplex.map_objEquiv_symm,
    Category.id_comp, Category.comp_id]

/-- **The universal homotopy** `pathπ ≫ f ⟹ pathπ ≫ g`. -/
def pathHomObj : Functor.HomObj (pathPullback f g) L Δ[1] where
  app x t := Happ f g x t
  naturality {x y} φ t := by
    rw [comp_Happ, rW_map_id, precomp_app_snd]
    change ((rW f g x).homEquiv (𝟙 _)).1.2.app y
        ((SSet.stdSimplex.map φ.unop).app y (taut y), (Δ[1] : SSet.{v}).map φ t) = _
    rw [taut_map]
    exact NatTrans.naturality_apply ((rW f g x).homEquiv (𝟙 _)).1.2 φ
      ((taut x, t) : (SSet.stdSimplex.obj x.unop ⊗ Δ[1]).obj x)

lemma pathHomObj_app (x : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj x) :
    (pathHomObj f g).app x t = Happ f g x t := rfl

/-- The vertex `ε` of `∂Δ[1]` in degree `m`. -/
def bdVert (ε : Fin 2) (x : SimplexCategoryᵒᵖ) : (∂Δ[1] : SSet.{v}).obj x :=
  ⟨SSet.stdSimplex.const 1 ε x, fun h => by
    obtain ⟨j, hj⟩ := h (1 - ε)
    have : (1 - ε) ≠ ε := by fin_cases ε <;> decide
    exact this hj.symm⟩

lemma val_bdVert (ε : Fin 2) (x : SimplexCategoryᵒᵖ) : val (bdVert ε x) = ε := rfl

lemma Happ_vert (ε : Fin 2) (x : SimplexCategoryᵒᵖ) :
    Happ f g x (SSet.stdSimplex.const 1 ε x) =
      pullback.fst _ _ ≫ (if ε = 0 then f.app x else g.app x) := by
  have hp := ((rW f g x).homEquiv (𝟙 _)).2
  have h := congrArg (fun φ => φ.app x (taut x, bdVert ε x)) hp
  change (bdPair (ptMap f _) (ptMap g _)).app x
      (((rW f g x).homEquiv (𝟙 _)).1.1.app x (taut x), bdVert ε x) =
    ((rW f g x).homEquiv (𝟙 _)).1.2.app x (taut x, (bdVert ε x).1) at h
  rw [bdPair_app, val_bdVert] at h
  have hb : ((rW f g x).homEquiv (𝟙 _)).1.1.app x (taut x) = pullback.fst _ _ := by
    change ((r₁ (B := B) x).homEquiv (𝟙 _ ≫ pullback.fst _ _)).app x (taut x) = _
    rw [Category.id_comp, r₁_homEquiv, taut, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact (congrArg (fun z => (pullback.fst _ _ : Wobj f g x ⟶ B.obj x) ≫ z) (B.map_id x)).trans
      (Category.comp_id _)
  rw [hb] at h
  refine h.symm.trans ?_
  split_ifs <;> rfl

/-- **The universal homotopy** of the path pullback. -/
def pathHomotopy : PHomotopy (pathπ f g ≫ f) (pathπ f g ≫ g) where
  H := pathHomObj f g
  h₀ m := (Happ_vert f g 0 _).trans (by simp only [↓reduceIte]; rfl)
  h₁ m := (Happ_vert f g 1 _).trans (by simp only [one_ne_zero, ↓reduceIte]; rfl)


/-! ### The universal prism -/

lemma ι₀_snd {A : SSet.{v}} {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    (SSet.ι₀.app m a).2 = SSet.stdSimplex.const 1 0 m := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

lemma ι₁_snd {A : SSet.{v}} {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    (SSet.ι₁.app m a).2 = SSet.stdSimplex.const 1 1 m := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

/-- **The universal prism** `Θ_X : W(X) ⊗ Δ[1] ⟶ L(X)`, `(y, t) ↦ y ≫ H_t`. -/
def Θ (X : D) : pt (pathPullback f g) X ⊗ Δ[1] ⟶ pt L X where
  app m := TypeCat.ofHom fun p => p.1 ≫ (pathHomObj f g).app m p.2
  naturality m m' φ := by
    ext ⟨y, t⟩
    change (y ≫ (pathPullback f g).map φ) ≫ (pathHomObj f g).app m' ((Δ[1] : SSet.{v}).map φ t) =
      (y ≫ (pathHomObj f g).app m t) ≫ L.map φ
    rw [Category.assoc, (pathHomObj f g).naturality φ t, Category.assoc]

lemma Θ_app {X : D} {m : SimplexCategoryᵒᵖ} (y : X ⟶ Wobj f g m) (t : (Δ[1] : SSet.{v}).obj m) :
    (Θ f g X).app m (y, t) = y ≫ Happ f g m t := rfl

/-- Naturality of the universal prism in `X`. -/
lemma Θ_nat {X X' : D} (u : X' ⟶ X) :
    (Functor.whiskerLeft (pathPullback f g) (coyoneda.map u.op) ▷ Δ[1]) ≫ Θ f g X' =
      Θ f g X ≫ Functor.whiskerLeft L (coyoneda.map u.op) := by
  ext m ⟨y, t⟩
  exact Category.assoc _ _ _

/-- The ends of the universal prism. -/
lemma ι₀_Θ (X : D) : SSet.ι₀ ≫ Θ f g X = ptMap (pathπ f g ≫ f) X := by
  ext m y
  change y ≫ Happ f g m (SSet.ι₀.app m y).2 = y ≫ (pathπ f g ≫ f).app m
  rw [ι₀_snd, Happ_vert]
  rfl

lemma ι₁_Θ (X : D) : SSet.ι₁ ≫ Θ f g X = ptMap (pathπ f g ≫ g) X := by
  ext m y
  change y ≫ Happ f g m (SSet.ι₁.app m y).2 = y ≫ (pathπ f g ≫ g).app m
  rw [ι₁_snd, Happ_vert]
  simp only [one_ne_zero, ↓reduceIte]
  rfl

/-- **The prism of the universal element** is the universal prism on the tautological simplex. -/
lemma prism_eq (x : SimplexCategoryᵒᵖ) :
    ((rW f g x).homEquiv (𝟙 _)).1.2 =
      ((SSet.yonedaEquiv (X := pt (pathPullback f g) (Wobj f g x)) (n := x.unop)).symm (𝟙 _) ▷
        Δ[1]) ≫ Θ f g (Wobj f g x) := by
  refine NatTrans.ext (funext fun m => ?_)
  ext ⟨z, t⟩
  change _ = (𝟙 _ ≫ (pathPullback f g).map (SSet.stdSimplex.objEquiv z).op) ≫ Happ f g m t
  rw [Category.id_comp, comp_Happ, rW_map_id, precomp_app_snd]
  change _ = ((rW f g x).homEquiv (𝟙 _)).1.2.app m
    ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z)).app m (taut m), t)
  congr 2
  rw [taut, ← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]

/-- **Prisms of points of the path pullback**: the prism of `u : X ⟶ W_n` is the universal prism
on `u`. -/
lemma rW_snd {x : SimplexCategoryᵒᵖ} {X : D} (u : X ⟶ Wobj f g x) :
    ((rW f g x).homEquiv u).1.2 =
      ((SSet.yonedaEquiv (X := pt (pathPullback f g) X) (n := x.unop)).symm u ▷ Δ[1]) ≫
        Θ f g X := by
  rw [homEquiv_eq_map]
  change ((rW f g x).homEquiv (𝟙 _)).1.2 ≫ Functor.whiskerLeft L (coyoneda.map u.op) = _
  rw [prism_eq, Category.assoc, ← Θ_nat, ← Category.assoc, ← comp_whiskerRight]
  congr 2
  rw [SSet.yonedaEquiv_symm_comp]
  congr 1
  exact Category.comp_id u

/-- The `B`-part of a point of the path pullback. -/
lemma rW_fst {x : SimplexCategoryᵒᵖ} {X : D} (u : X ⟶ Wobj f g x) :
    ((rW f g x).homEquiv u).1.1 =
      (SSet.yonedaEquiv (X := pt B X) (n := x.unop)).symm (u ≫ (pathπ f g).app x) := rfl

end

end PathPullback

end StableAdams.EtaleHomotopyType
