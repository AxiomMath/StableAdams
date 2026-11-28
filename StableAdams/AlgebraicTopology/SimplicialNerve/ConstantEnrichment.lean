module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The coherent nerve of a constantly enriched category is its nerve

For an ordinary category `B` with constant hom simplicial sets, an enriched functor `T[n] → B` is
constant on every endpoint-subset nerve (each is connected: any two endpoint-subsets lie in their
union), so it assigns one arrow to each interval, compatibly with composition; conversely every
chain of arrows gives such a functor. Hence `N_hc B ≅ N B`, naturally, preserving vertices and
consecutive arrows.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace DiscreteHc

universe v u

open SSet Binerve CoCart

variable {B : Type u} [Category.{v} B] {n : ℕ}

/-- The minimal path `{a, b}`. -/
def pairPath (a b : Binerve.T.{v} n) (hab : a.as ≤ b.as) : a ⟶ b :=
  ⟨{a.as, b.as}, Or.inl rfl, Or.inr rfl,
    fun k hk => by rcases hk with rfl | rfl; exacts [le_rfl, hab],
    fun k hk => by rcases hk with rfl | rfl; exacts [hab, le_rfl]⟩

/-- The union of two paths with the same endpoints. -/
def pathUnion {a b : Binerve.T.{v} n} (S S' : a ⟶ b) : a ⟶ b :=
  ⟨S.I ∪ S'.I, Or.inl S.left, Or.inl S.right,
    fun k hk => by rcases hk with hk | hk; exacts [S.left_le k hk, S'.left_le k hk],
    fun k hk => by rcases hk with hk | hk; exacts [S.le_right k hk, S'.le_right k hk]⟩

/-- The inclusion `S ⊆ S ∪ S'`. -/
def inclLeft {a b : Binerve.T.{v} n} (S S' : a ⟶ b) : S ⟶ pathUnion S S' := ⟨⟨⟨Set.subset_union_left⟩⟩⟩

/-- The inclusion `S' ⊆ S ∪ S'`. -/
def inclRight {a b : Binerve.T.{v} n} (S S' : a ⟶ b) : S' ⟶ pathUnion S S' := ⟨⟨⟨Set.subset_union_right⟩⟩⟩

/-- A vertex of the hom simplicial set: a path. -/
def vtx {a b : Binerve.T.{v} n} (S : a ⟶ b) : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋0⦌) :=
  ComposableArrows.mk₀ S

/-- An edge of the hom simplicial set: an inclusion of paths. -/
def edge {a b : Binerve.T.{v} n} {S S' : a ⟶ b} (f : S ⟶ S') :
    (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋1⦌) :=
  ComposableArrows.mk₁ f

/-- The initial path of a simplex of the hom simplicial set. -/
def pathOf {a b : Binerve.T.{v} n} {q : ℕ} (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋q⦌)) :
    a ⟶ b :=
  (show ComposableArrows (a ⟶ b) q from x).obj 0

lemma restrict_vertex {a b : Binerve.T.{v} n} {q : ℕ}
    (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋q⦌)) :
    (EnrichedCategory.Hom (V := SSet.{v}) a b).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op x = vtx (pathOf x) :=
  ComposableArrows.ext₀ rfl

lemma edge_zero {a b : Binerve.T.{v} n} {S S' : a ⟶ b} (f : S ⟶ S') :
    (EnrichedCategory.Hom (V := SSet.{v}) a b).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (edge f) = vtx S :=
  ComposableArrows.ext₀ rfl

lemma edge_one {a b : Binerve.T.{v} n} {S S' : a ⟶ b} (f : S ⟶ S') :
    (EnrichedCategory.Hom (V := SSet.{v}) a b).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (edge f) = vtx S' :=
  ComposableArrows.ext₀ rfl

variable (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) (ConstEnr B))

/-- **The arrow of an interval**: the value on the minimal path. -/
def value (a b : Binerve.T.{v} n) (hab : a.as ≤ b.as) : toB (G.obj a) ⟶ toB (G.obj b) :=
  (G.map a b).app (Opposite.op ⦋0⦌) (vtx (pairPath a b hab))

lemma map_restrict {a b : Binerve.T.{v} n} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj U) :
    (G.map a b).app V ((EnrichedCategory.Hom (V := SSet.{v}) a b).map θ x) = (G.map a b).app U x :=
  NatTrans.naturality_apply (G.map a b) θ x

lemma map_edge {a b : Binerve.T.{v} n} {S S' : a ⟶ b} (f : S ⟶ S') :
    (G.map a b).app (Opposite.op ⦋0⦌) (vtx S) = (G.map a b).app (Opposite.op ⦋0⦌) (vtx S') := by
  rw [← edge_zero f, ← edge_one f, map_restrict, map_restrict]

/-- **Enriched functors into a constant enrichment are constant on each interval.** -/
lemma map_eq_value {a b : Binerve.T.{v} n} {q : ℕ}
    (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋q⦌)) :
    (G.map a b).app _ x = value G a b (SimplicialThickening.Path.le (pathOf x)) := by
  rw [← map_restrict G (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op x, restrict_vertex,
    map_edge G (inclLeft (pathOf x) (pairPath a b (SimplicialThickening.Path.le (pathOf x)))),
    ← map_edge G (inclRight (pathOf x) (pairPath a b (SimplicialThickening.Path.le (pathOf x))))]
  rfl

lemma value_id (a : Binerve.T.{v} n) : value G a a le_rfl = 𝟙 (toB (G.obj a)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id a) (Opposite.op ⦋0⦌)) PUnit.unit
  exact (map_eq_value G (q := 0) ((eId SSet.{v} a).app _ PUnit.unit)).symm.trans h

lemma value_comp (a c b : Binerve.T.{v} n) (h₁ : a.as ≤ c.as) (h₂ : c.as ≤ b.as) :
    value G a b (h₁.trans h₂) = value G a c h₁ ≫ value G c b h₂ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp a c b) (Opposite.op ⦋0⦌))
    ((vtx (pairPath a c h₁), vtx (pairPath c b h₂)) :
      ((EnrichedCategory.Hom (V := SSet.{v}) a c) ⊗ (EnrichedCategory.Hom (V := SSet.{v}) c b) : SSet.{v}).obj _)
  exact (map_eq_value G (q := 0) ((eComp SSet.{v} a c b).app _ (vtx (pairPath a c h₁), vtx (pairPath c b h₂)))).symm.trans h

/-! ### Coherent simplices are chains of arrows -/

/-- **The chain of interval arrows** of a coherent simplex. -/
def toChain : ComposableArrows B n where
  obj k := toB (G.obj (SimplicialThickening.mk (ULift.up k)))
  map {k l} f := value G (SimplicialThickening.mk (ULift.up k)) (SimplicialThickening.mk (ULift.up l))
    (show ULift.up.{v} k ≤ ULift.up l from (leOfHom f : k ≤ l))
  map_id k := value_id G _
  map_comp {k l m} f g := value_comp G _ _ _ (show ULift.up.{v} k ≤ ULift.up l from (leOfHom f : k ≤ l))
    (show ULift.up.{v} l ≤ ULift.up m from (leOfHom g : l ≤ m))

/-- The initial path of a simplex of the hom simplicial set, at any level. -/
def pathOf' {a b : Binerve.T.{v} n} {U : SimplexCategoryᵒᵖ} (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj U) :
    a ⟶ b :=
  (show ComposableArrows (a ⟶ b) U.unop.len from x).obj 0

variable (B) in
/-- **The coherent simplex of a chain**: the constant interval maps. -/
def ofChain (X : ComposableArrows B n) : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) (ConstEnr B) where
  obj t := (X.obj t.as.down : B)
  map a b :=
    { app := fun U => ↾fun x => X.map (homOfLE (show a.as.down ≤ b.as.down from (SimplicialThickening.Path.le (pathOf' x) : a.as ≤ b.as)))
      naturality := fun _ _ _ => rfl }
  map_id a := by
    ext U x
    exact X.map_id _
  map_comp a c b := by
    ext U x
    exact X.map_comp _ _

lemma toChain_ofChain (X : ComposableArrows B n) : toChain (ofChain B X) = X := by
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma ofChain_toChain : ofChain B (toChain G) = G := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun a b => ?_
  change (ofChain B (toChain G)).map a b ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨q⟩⟩ := U
  exact (map_eq_value G x).symm

variable (B n) in
/-- **`N_hc(B)_n ≃ N(B)_n`.** -/
def chainEquiv : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) (ConstEnr B) ≃ ComposableArrows B n where
  toFun := toChain
  invFun := ofChain B
  left_inv := ofChain_toChain
  right_inv := toChain_ofChain

end DiscreteHc

namespace DiscreteHc

universe v u

open SSet Binerve CoCart

variable (B : Type u) [Category.{v} B]

lemma toChain_comp_functor {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) (ConstEnr B)) :
    toChain ((SimplicialThickening.functor α.toOrderHom.uliftMap).comp SSet.{v} G) =
      (toChain G).whiskerLeft (SimplexCategory.toCat.map α).toFunctor := by
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact map_eq_value G _

/-- **`N_hc(B) ≅ N(B)`** for the constant enrichment of an ordinary category. -/
def hcIso : hcNerve.{v, u} (ConstEnr B) ≅ nerve B :=
  NatIso.ofComponents (fun N => (chainEquiv B N.unop.len).toIso) (fun {N N'} f => by
    ext G
    exact toChain_comp_functor B f.unop G)

lemma hcIso_hom_app (N : SimplexCategoryᵒᵖ) (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} N.unop.len) (ConstEnr B)) :
    (hcIso B).hom.app N G = toChain G := rfl

/-- **Vertices are preserved**: the objects of the chain are the objects of the coherent simplex. -/
lemma hcIso_obj (N : SimplexCategoryᵒᵖ) (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} N.unop.len) (ConstEnr B))
    (k : Fin (N.unop.len + 1)) :
    ((hcIso B).hom.app N G).obj k = toB (G.obj (SimplicialThickening.mk (ULift.up k))) := rfl

/-- **Consecutive arrows are preserved**: the arrow `k → k+1` of the chain is the value of the
coherent simplex on the minimal path `{k, k+1}`. -/
lemma hcIso_map_succ {n : ℕ} (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) (ConstEnr B)) (k : Fin n) :
    ((hcIso B).hom.app (Opposite.op ⦋n⦌) G).map (homOfLE (Fin.castSucc_le_succ k)) =
      (G.map (SimplicialThickening.mk (ULift.up k.castSucc)) (SimplicialThickening.mk (ULift.up k.succ))).app
        (Opposite.op ⦋0⦌) (vtx (pairPath _ _ (show ULift.up.{v} k.castSucc ≤ ULift.up k.succ from
          (Fin.castSucc_le_succ k : k.castSucc ≤ k.succ)))) := rfl

variable {B}

variable {O O' : Type u} [EnrichedCategory SSet.{v} O] [EnrichedCategory SSet.{v} O']

/-- The coherent nerve of an enriched functor: postcomposition. -/
def hcMap (H : EnrichedFunctor SSet.{v} O O') : hcNerve.{v, u} O ⟶ hcNerve.{v, u} O' where
  app N := ↾fun G => G.comp SSet.{v} H
  naturality _ _ _ := rfl

end DiscreteHc


end StableAdams.SectionedFibrationClassification
