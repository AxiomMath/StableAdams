module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Presentation
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# `𝔖 K` as an `SSet`-enriched category, and its canonical simplex functors

The simplicial operators act letterwise on the level categories (`opF`), the hom simplicial sets
are `𝔖 K(x, y)_m = (x ⟶ y in 𝔖 K_m)`, and composition/identities are levelwise. For each simplex
`σ ∈ K_n`, `ι σ : T[n] → 𝔖 K` is the defining enriched functor; `η : K → N_hc 𝔖 K` sends `σ` to
`ι σ`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

universe w u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp Lvl lvlMap hcNerve)

variable {K : SSet.{u}}

lemma gen_congr {m : ℕ} {n : ℕ} {σ : K _⦋n⦌} {a b : T.{u} n}
    {p p' : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)} (hp : p = p') {x y : Q K m}
    (h : vtx K σ a = x ∧ vtx K σ b = y) (h' : vtx K σ a = x ∧ vtx K σ b = y) :
    gen (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y) = gen (⟨⟨n, σ, a, b, p'⟩, h'⟩ : x ⟶ y) := by
  subst hp; rfl

lemma gen_heq {m : ℕ} {x y x' y' : Q K m} (hx : x = x') (hy : y = y') (l : Letter K m)
    (h : l.src = x ∧ l.tgt = y) (h' : l.src = x' ∧ l.tgt = y') :
    HEq (gen (⟨l, h⟩ : x ⟶ y)) (gen (⟨l, h'⟩ : x' ⟶ y')) := by
  subst hx hy; rfl

/-! ### The operators -/

/-- The letterwise operator, into the level category. -/
def opQ {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) : Q K m ⥤q C K k where
  obj x := mkO K k x
  map {x y} e := gen (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y)

lemma lid_map {n m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) (a : T.{u} n) :
    (EnrichedCategory.Hom (V := SSet.{u}) a a).map φ.op (lid m a) = lid k a :=
  (lvlMap (O := T.{u} n) φ).map_id ⟨a⟩

lemma lcomp_map {n m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) {a b c : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌))
    (q : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋m⦌)) :
    (EnrichedCategory.Hom (V := SSet.{u}) a c).map φ.op (lcomp m p q) =
      lcomp k ((EnrichedCategory.Hom (V := SSet.{u}) a b).map φ.op p)
        ((EnrichedCategory.Hom (V := SSet.{u}) b c).map φ.op q) :=
  (lvlMap (O := T.{u} n) φ).map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) p q

lemma opQ_resp {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) (x y : Paths (Q K m)) (f₁ f₂ : x ⟶ y)
    (h : R K m f₁ f₂) : (Paths.lift (opQ φ)).map f₁ = (Paths.lift (opQ φ)).map f₂ := by
  cases h with
  | ident σ a hx =>
    change 𝟙 _ ≫ gen _ = 𝟙 _
    rw [Category.id_comp]
    exact (gen_congr (lid_map φ a) _ _).trans (CategoryTheory.Quotient.sound (R K k) (R.ident (m := k) σ a hx))
  | comp σ a b c p q hx hy hz =>
    change (𝟙 _ ≫ gen _) ≫ gen _ = 𝟙 _ ≫ gen _
    rw [Category.id_comp, Category.id_comp]
    exact ((Quotient.functor _).map_comp _ _).symm.trans
      ((CategoryTheory.Quotient.sound (R K k) (R.comp (m := k) σ a b c _ _ hx hy hz)).trans (gen_congr (lcomp_map φ p q) _ _).symm)
  | reidx θ σ a b p h1 h2 =>
    change 𝟙 _ ≫ gen _ = 𝟙 _ ≫ gen _
    rw [Category.id_comp, Category.id_comp]
    exact (CategoryTheory.Quotient.sound (R K k) (R.reidx (m := k) θ σ a b _ h1 h2)).trans
      (gen_congr (NatTrans.naturality_apply ((tf θ).map a b) φ.op p) _ _)

/-- **The simplicial operator `φ^* : 𝔖 K_m → 𝔖 K_k`** (identity on objects). -/
def opF {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) : C K m ⥤ C K k :=
  CategoryTheory.Quotient.lift (R K m) (Paths.lift (opQ φ)) (opQ_resp φ)

lemma opF_gen {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) {x y : Q K m} (e : x ⟶ y) :
    (opF φ).map (gen e) = gen (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y) :=
  Paths.lift_toPath (opQ φ) e

lemma opF_id_heq {m : ℕ} {X Y : C K m} (f : X ⟶ Y) : HEq ((opF (𝟙 ⦋m⦌)).map f) f :=
  C.map_heq (opF (𝟙 ⦋m⦌)) (𝟭 _) (fun _ => rfl) (fun x y e => by
    rw [opF_gen]
    refine heq_of_eq ?_
    exact gen_congr (Functor.map_id_apply (EnrichedCategory.Hom (V := SSet.{u}) e.1.a e.1.b) _ _)
      _ _) f

lemma opF_comp_heq {m k j : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) (ψ : ⦋j⦌ ⟶ ⦋k⦌) {X Y : C K m} (f : X ⟶ Y) :
    HEq ((opF (ψ ≫ φ)).map f) ((opF ψ).map ((opF φ).map f)) :=
  C.map_heq (opF (ψ ≫ φ)) (opF φ ⋙ opF ψ) (fun _ => rfl) (fun x y e => by
    change HEq ((opF (ψ ≫ φ)).map (gen e)) ((opF ψ).map ((opF φ).map (gen e)))
    rw [opF_gen, opF_gen]
    refine heq_of_eq ((gen_congr ?_ _ _).trans
      (opF_gen ψ (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y)).symm)
    change (EnrichedCategory.Hom (V := SSet.{u}) e.1.a e.1.b).map (ψ ≫ φ).op e.1.p =
      (EnrichedCategory.Hom (V := SSet.{u}) e.1.a e.1.b).map ψ.op
      ((EnrichedCategory.Hom (V := SSet.{u}) e.1.a e.1.b).map φ.op e.1.p)
    rw [op_comp, Functor.map_comp_apply]) f

/-! ### The simplicial category `𝔖 K` -/

variable (K) in
/-- **The objects of `𝔖 K`**: the vertices of `K`. -/
structure Rig : Type u where
  /-- the vertex -/
  as : K _⦋0⦌

/-- **The hom simplicial set** `𝔖 K(x, y)`. -/
def homS (x y : Rig K) : SSet.{u} where
  obj m := mkO K m.unop.len x.as ⟶ mkO K m.unop.len y.as
  map φ := ↾fun f => (opF φ.unop).map f
  map_id m := by
    ext f
    exact eq_of_heq (opF_id_heq f)
  map_comp φ ψ := by
    ext f
    exact eq_of_heq (opF_comp_heq φ.unop ψ.unop f)

lemma homS_map {x y : Rig K} {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k) (f : (homS x y).obj m) :
    (homS x y).map φ f = (opF φ.unop).map f := rfl

/-- Identities of `𝔖 K`. -/
def idS (x : Rig K) : 𝟙_ SSet.{u} ⟶ homS x x where
  app m := ↾fun _ => 𝟙 _
  naturality m k φ := by
    ext
    exact ((opF φ.unop).map_id (mkO K _ x.as)).symm

/-- Composition of `𝔖 K`. -/
def compS (x y z : Rig K) : homS x y ⊗ homS y z ⟶ homS x z where
  app m := ↾fun fg => fg.1 ≫ fg.2
  naturality m k φ := by
    ext fg
    exact ((opF φ.unop).map_comp (X := mkO K _ x.as) (Y := mkO K _ y.as) (Z := mkO K _ z.as)
      fg.1 fg.2).symm

/-- **`𝔖 K` is a simplicial category.** -/
instance : EnrichedCategory SSet.{u} (Rig K) where
  Hom := homS
  id := idS
  comp := compS
  id_comp x y := by
    ext m f
    exact Category.id_comp (X := mkO K m.unop.len x.as) f
  comp_id x y := by
    ext m f
    exact Category.comp_id (X := mkO K m.unop.len x.as) f
  assoc x y z t := by
    ext m f
    exact Category.assoc (W := mkO K m.unop.len x.as) f.1 f.2.1 f.2.2

lemma rig_hom (x y : Rig K) : (EnrichedCategory.Hom (V := SSet.{u}) x y) = homS x y := rfl

lemma rig_lid (m : ℕ) (x : Rig K) : lid m x = 𝟙 (mkO K m x.as) := rfl

lemma rig_lcomp (m : ℕ) {x y z : Rig K} (f : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj (op ⦋m⦌))
    (g : (EnrichedCategory.Hom (V := SSet.{u}) y z).obj (op ⦋m⦌)) :
    lcomp m f g = (f ≫ g : mkO K m x.as ⟶ mkO K m z.as) := rfl

/-! ### The canonical simplex functors and the unit -/

/-- **The defining enriched functor `ι σ : T[n] → 𝔖 K`** of a simplex. -/
def iota {n : ℕ} (σ : K _⦋n⦌) : EnrichedFunctor SSet.{u} (T.{u} n) (Rig K) where
  obj a := ⟨vtx K σ a⟩
  map a b :=
    { app := fun m => ↾fun p => gen (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q K m.unop.len) _ (vtx K σ a) (vtx K σ b))
      naturality := fun m k φ => by
        ext p
        exact (opF_gen φ.unop (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ :
          @Quiver.Hom (Q K m.unop.len) _ (vtx K σ a) (vtx K σ b))).symm }
  map_id a := by
    ext m u
    cases u
    exact CategoryTheory.Quotient.sound _ (R.ident σ a rfl)
  map_comp a b c := by
    ext m pq
    exact (CategoryTheory.Quotient.sound _ (R.comp σ a b c pq.1 pq.2 rfl rfl rfl)).symm.trans
      ((Quotient.functor (R K _)).map_comp _ _)

lemma iota_map_app {n : ℕ} (σ : K _⦋n⦌) (a b : T.{u} n) (m : ℕ)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)) :
    ((iota σ).map a b).app (op ⦋m⦌) p =
      gen (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q K m) _ (vtx K σ a) (vtx K σ b)) := rfl

lemma iota_reidx {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) :
    iota (K.map θ.op σ) = (tf θ).comp SSet.{u} (iota σ) := by
  refine enrFun_ext_heq (fun a => congrArg Rig.mk (vtx_map θ σ a)) fun a b m p => ?_
  change HEq (gen _) (gen _)
  refine (gen_heq (vtx_map θ σ a) (vtx_map θ σ b) _ _
    ⟨vtx_map θ σ a, vtx_map θ σ b⟩).trans (heq_of_eq ?_)
  exact CategoryTheory.Quotient.sound _ (R.reidx θ σ a b p _ ⟨rfl, rfl⟩)

variable (K) in
/-- **The unit `η : K → N_hc 𝔖 K`**, `σ ↦ ι σ`. -/
def eta : K ⟶ hcNerve.{u, u} (Rig K) where
  app N := ↾fun σ => iota σ
  naturality N N' f := by
    ext σ
    exact iota_reidx f.unop σ

lemma eta_app {n : ℕ} (σ : K _⦋n⦌) : (eta K).app (op ⦋n⦌) σ = iota σ := rfl

end StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction
