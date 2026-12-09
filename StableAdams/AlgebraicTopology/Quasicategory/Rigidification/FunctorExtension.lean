module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.EnrichedCategory
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Enriched functors out of `𝔖 K`: construction from letters, extension, uniqueness

* `mkFun`: an enriched functor `𝔖 K → A` from an object map `K₀ → A` and values on letters that
  respect the three generating relations and the simplicial operators;
* `ext f`: for `f : K → N_hc A` the extension `𝔖 K → A`, value `f(σ)(p)` on the letter `(σ, p)`;
* `eta_comp_hcMap_ext`: `η ≫ N_hc (ext f) = f`;
* `eq_of_eta_comp`: an enriched functor out of `𝔖 K` is determined by `η ≫ N_hc G`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

universe w u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp Lvl lvlMap hcNerve)
open StableAdams.SectionedFibrationClassification.DiscreteHc (hcMap)

section Generic

variable {O : Type*} [EnrichedCategory SSet.{u} O] {P : Type*} [EnrichedCategory SSet.{u} P]

/-- Provenance: copy of `StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK.map_lcomp` (generic). -/
lemma fmap_lcomp (F : EnrichedFunctor SSet.{u} O P) (p : ℕ) {a b c : O}
    (f : (EnrichedCategory.Hom a b : SSet.{u}).obj (op ⦋p⦌))
    (g : (EnrichedCategory.Hom b c : SSet.{u}).obj (op ⦋p⦌)) :
    (F.map a c).app (op ⦋p⦌) (lcomp p f g) =
      lcomp p ((F.map a b).app (op ⦋p⦌) f) ((F.map b c).app (op ⦋p⦌) g) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) (op ⦋p⦌))
    (show ((EnrichedCategory.Hom a b : SSet.{u}) ⊗ (EnrichedCategory.Hom b c : SSet.{u})).obj
      (op ⦋p⦌) from (f, g))
  exact h

/-- Provenance: copy of `StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK.map_lid` (generic). -/
lemma fmap_lid (F : EnrichedFunctor SSet.{u} O P) (p : ℕ) (a : O) :
    (F.map a a).app (op ⦋p⦌) (lid p a) = lid p (F.obj a) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id a) (op ⦋p⦌)) PUnit.unit
  exact h

lemma fmap_heq_of_eq {F F' : EnrichedFunctor SSet.{u} O P} (h : F = F') (a b : O)
    {m : SimplexCategoryᵒᵖ} (z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj m) :
    HEq ((F.map a b).app m z) ((F'.map a b).app m z) := by
  subst h; rfl

end Generic

variable {K : SSet.{u}} {A : Type w} [EnrichedCategory SSet.{u} A]

/-! ### Enriched functors from letter data -/

/-- **Letter data** for an enriched functor `𝔖 K → A`. -/
structure LetterData (K : SSet.{u}) (A : Type w) [EnrichedCategory SSet.{u} A] where
  /-- the object map -/
  F : K _⦋0⦌ → A
  /-- the value on a letter -/
  ψ : ∀ (m : ℕ) {x y : K _⦋0⦌}, @Quiver.Hom (Q K m) _ x y →
    (EnrichedCategory.Hom (V := SSet.{u}) (F x) (F y)).obj (op ⦋m⦌)
  hid : ∀ (m n : ℕ) (σ : K _⦋n⦌) (a : T.{u} n) {x : K _⦋0⦌} (h : vtx K σ a = x),
    ψ m (⟨⟨n, σ, a, a, lid m a⟩, h, h⟩ : @Quiver.Hom (Q K m) _ x x) = lid m (F x)
  hcomp : ∀ (m n : ℕ) (σ : K _⦋n⦌) (a b c : T.{u} n)
      (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌))
      (q : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋m⦌)) {x y z : K _⦋0⦌}
      (hx : vtx K σ a = x) (hy : vtx K σ b = y) (hz : vtx K σ c = z),
    lcomp m (ψ m (⟨⟨n, σ, a, b, p⟩, hx, hy⟩ : @Quiver.Hom (Q K m) _ x y))
        (ψ m (⟨⟨n, σ, b, c, q⟩, hy, hz⟩ : @Quiver.Hom (Q K m) _ y z)) =
      ψ m (⟨⟨n, σ, a, c, lcomp m p q⟩, hx, hz⟩ : @Quiver.Hom (Q K m) _ x z)
  hre : ∀ (m n n' : ℕ) (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a b : T.{u} n)
      (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)) {x y : K _⦋0⦌}
      (h1 : vtx K (K.map θ.op σ) a = x ∧ vtx K (K.map θ.op σ) b = y)
      (h2 : vtx K σ ((tf θ).obj a) = x ∧ vtx K σ ((tf θ).obj b) = y),
    ψ m (⟨⟨n, K.map θ.op σ, a, b, p⟩, h1⟩ : @Quiver.Hom (Q K m) _ x y) =
      ψ m (⟨⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩, h2⟩ :
        @Quiver.Hom (Q K m) _ x y)
  hnat : ∀ (m k : ℕ) (φ : ⦋k⦌ ⟶ ⦋m⦌) {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K m) _ x y),
    (EnrichedCategory.Hom (V := SSet.{u}) (F x) (F y)).map φ.op (ψ m e) =
      ψ k (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y)

namespace LetterData

variable (D : LetterData K A)

/-- The prefunctor on letters of degree `m`. -/
def pre (m : ℕ) : Q K m ⥤q Lvl A m where
  obj x := ⟨D.F x⟩
  map e := D.ψ m e

lemma resp (m : ℕ) (x y : Paths (Q K m)) (f₁ f₂ : x ⟶ y) (h : R K m f₁ f₂) :
    (Paths.lift (D.pre m)).map f₁ = (Paths.lift (D.pre m)).map f₂ := by
  cases h with
  | ident σ a hx =>
    change 𝟙 _ ≫ (D.pre m).map _ = 𝟙 _
    rw [Category.id_comp]
    exact D.hid m _ σ a hx
  | comp σ a b c p q hx hy hz =>
    change (𝟙 _ ≫ (D.pre m).map _) ≫ (D.pre m).map _ = 𝟙 _ ≫ (D.pre m).map _
    rw [Category.id_comp, Category.id_comp]
    exact D.hcomp m _ σ a b c p q hx hy hz
  | reidx θ σ a b p h1 h2 =>
    change 𝟙 _ ≫ (D.pre m).map _ = 𝟙 _ ≫ (D.pre m).map _
    rw [Category.id_comp, Category.id_comp]
    exact D.hre m _ _ θ σ a b p h1 h2

/-- The level functor `𝔖 K_m → A_m`. -/
def lev (m : ℕ) : C K m ⥤ Lvl A m :=
  CategoryTheory.Quotient.lift (R K m) (Paths.lift (D.pre m)) (D.resp m)

lemma lev_gen (m : ℕ) {x y : Q K m} (e : x ⟶ y) : (D.lev m).map (gen e) = D.ψ m e :=
  Paths.lift_toPath (D.pre m) e

lemma lev_nat_heq {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) {X Y : C K m} (f : X ⟶ Y) :
    HEq ((D.lev k).map ((opF φ).map f)) ((lvlMap φ).map ((D.lev m).map f)) :=
  C.map_heq (opF φ ⋙ D.lev k) (D.lev m ⋙ lvlMap φ) (fun _ => rfl) (fun x y e => by
    change HEq ((D.lev k).map ((opF φ).map (gen e))) ((lvlMap φ).map ((D.lev m).map (gen e)))
    rw [opF_gen, D.lev_gen m e]
    exact (heq_of_eq (D.lev_gen k (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y))).trans
      (heq_of_eq (D.hnat m k φ e).symm)) f

/-- **The enriched functor `𝔖 K → A`** defined by letter data. -/
def toFun : EnrichedFunctor SSet.{u} (Rig K) A where
  obj x := D.F x.as
  map x y :=
    { app := fun m => ↾fun f => (D.lev m.unop.len).map f
      naturality := fun m k φ => by
        ext f
        exact (eq_of_heq (D.lev_nat_heq φ.unop f)) }
  map_id x := by
    ext m u
    exact (D.lev m.unop.len).map_id (mkO K _ x.as)
  map_comp x y z := by
    ext m fg
    exact (D.lev m.unop.len).map_comp (X := mkO K _ x.as) (Y := mkO K _ y.as) (Z := mkO K _ z.as)
      fg.1 fg.2

lemma toFun_gen (m : ℕ) (x y : Rig K) (e : @Quiver.Hom (Q K m) _ x.as y.as) :
    ((D.toFun.map x y).app (op ⦋m⦌)) (gen e) = D.ψ m e :=
  D.lev_gen m e

end LetterData

/-! ### Uniqueness -/

/-- The level functor of an enriched functor out of `𝔖 K`. -/
def levOf (G : EnrichedFunctor SSet.{u} (Rig K) A) (m : ℕ) : C K m ⥤ Lvl A m where
  obj X := ⟨G.obj ⟨X.as⟩⟩
  map {X Y} f := (G.map ⟨X.as⟩ ⟨Y.as⟩).app (op ⦋m⦌) f
  map_id X := fmap_lid G m ⟨X.as⟩
  map_comp {X Y Z} f g := fmap_lcomp G m (a := ⟨X.as⟩) (b := ⟨Y.as⟩) (c := ⟨Z.as⟩) f g

lemma iota_map_gen {m : ℕ} (l : Letter K m) :
    ((iota l.σ).map l.a l.b).app (op ⦋m⦌) l.p =
      gen (⟨l, rfl, rfl⟩ : @Quiver.Hom (Q K m) _ l.src l.tgt) := rfl

/-- **Uniqueness**: an enriched functor out of `𝔖 K` is determined by its composites with the
simplex functors `ι σ`, i.e. by `η ≫ N_hc G`. -/
theorem eq_of_iota_comp {G G' : EnrichedFunctor SSet.{u} (Rig K) A}
    (h : ∀ (n : ℕ) (σ : K _⦋n⦌), (iota σ).comp SSet.{u} G = (iota σ).comp SSet.{u} G') : G = G' := by
  have hobj : ∀ x : Rig K, G.obj x = G'.obj x := by
    rintro ⟨x⟩
    have := congrArg (fun F => EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up 0))) (h 0 x)
    simp only [EnrichedFunctor.comp_obj] at this
    change G.obj ⟨vtx K x _⟩ = G'.obj ⟨vtx K x _⟩ at this
    rwa [vtx_zero] at this
  refine enrFun_ext_heq hobj fun x y m z => ?_
  have hm : ∀ {X Y : C K m.unop.len} (f : X ⟶ Y), HEq ((levOf G _).map f) ((levOf G' _).map f) :=
    C.map_heq (levOf G _) (levOf G' _) (fun X => congrArg _ (hobj _)) (fun x y e => by
      obtain ⟨l, rfl, rfl⟩ := e
      exact fmap_heq_of_eq (h l.n l.σ) l.a l.b l.p)
  exact hm (X := mkO K _ x.as) (Y := mkO K _ y.as) z

/-! ### The extension of a map into the coherent nerve -/

section Extension

variable {A : Type u} [EnrichedCategory SSet.{u} A] (f : K ⟶ hcNerve.{u, u} A)

theorem eq_of_eta_comp {G G' : EnrichedFunctor SSet.{u} (Rig K) A}
    (h : eta K ≫ hcMap G = eta K ≫ hcMap G') : G = G' :=
  eq_of_iota_comp fun n σ => ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) σ

/-- The object map of the extension: the value of `f` on a vertex. -/
def extObj (x : K _⦋0⦌) : A := (f.app (op ⦋0⦌) x).obj (SimplicialThickening.mk (ULift.up 0))

lemma extObj_vtx {n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) :
    extObj f (vtx K σ a) = (f.app (op ⦋n⦌) σ).obj a := by
  unfold extObj vtx
  rw [NatTrans.naturality_apply f]
  rfl

lemma f_reidx {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) :
    f.app (op ⦋n⦌) (K.map θ.op σ) = (tf θ).comp SSet.{u} (f.app (op ⦋n'⦌) σ) :=
  NatTrans.naturality_apply f θ.op σ

/-- The value of the extension on a letter. -/
def extψ (m : ℕ) {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K m) _ x y) :
    (EnrichedCategory.Hom (V := SSet.{u}) (extObj f x) (extObj f y)).obj (op ⦋m⦌) :=
  tr ((extObj_vtx f e.1.σ e.1.a).symm.trans (congrArg (extObj f) e.2.1))
    ((extObj_vtx f e.1.σ e.1.b).symm.trans (congrArg (extObj f) e.2.2))
    (((f.app (op ⦋e.1.n⦌) e.1.σ).map e.1.a e.1.b).app (op ⦋m⦌) e.1.p)

lemma extψ_heq (m : ℕ) {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K m) _ x y) :
    HEq (extψ f m e) (((f.app (op ⦋e.1.n⦌) e.1.σ).map e.1.a e.1.b).app (op ⦋m⦌) e.1.p) :=
  tr_heq _ _ _

/-- The letter data of the extension. -/
def extData : LetterData K A where
  F := extObj f
  ψ m _ _ e := extψ f m e
  hid m n σ a x h := by
    refine eq_of_heq ((extψ_heq f m _).trans ?_)
    exact (heq_of_eq (fmap_lid (f.app _ σ) m a)).trans
      (lid_heq m ((extObj_vtx f σ a).symm.trans (congrArg _ h)))
  hcomp m n σ a b c p q x y z hx hy hz := by
    refine eq_of_heq ((lcomp_heq m ((extObj_vtx f σ a).symm.trans (congrArg _ hx)).symm
      ((extObj_vtx f σ b).symm.trans (congrArg _ hy)).symm
      ((extObj_vtx f σ c).symm.trans (congrArg _ hz)).symm (extψ_heq f m _) (extψ_heq f m _)).trans ?_)
    exact (heq_of_eq (fmap_lcomp (f.app _ σ) m p q)).symm.trans
      (extψ_heq f m (⟨⟨n, σ, a, c, lcomp m p q⟩, hx, hz⟩ : @Quiver.Hom (Q K m) _ x z)).symm
  hre m n n' θ σ a b p x y h1 h2 := by
    refine eq_of_heq ((extψ_heq f m _).trans (HEq.trans ?_ (extψ_heq f m _).symm))
    exact fmap_heq_of_eq (f_reidx f θ σ) a b p
  hnat m k φ x y e := by
    refine eq_of_heq ((homMap_heq ((extObj_vtx f e.1.σ e.1.a).symm.trans (congrArg _ e.2.1)).symm
      ((extObj_vtx f e.1.σ e.1.b).symm.trans (congrArg _ e.2.2)).symm φ.op (extψ_heq f m e)).trans
      (HEq.trans ?_ (extψ_heq f k _).symm))
    exact heq_of_eq (NatTrans.naturality_apply ((f.app (op ⦋e.1.n⦌) e.1.σ).map e.1.a e.1.b) φ.op
      e.1.p).symm

/-- **The extension `𝔖 K → A`** of a simplicial map `f : K → N_hc A`. -/
def ext : EnrichedFunctor SSet.{u} (Rig K) A := (extData f).toFun

lemma ext_obj (x : Rig K) : (ext f).obj x = extObj f x.as := rfl

/-- **The extension restricts to `f`**: `ι σ ⋙ ext f = f σ` for every simplex. -/
theorem iota_comp_ext {n : ℕ} (σ : K _⦋n⦌) :
    (iota σ).comp SSet.{u} (ext f) = f.app (op ⦋n⦌) σ := by
  refine enrFun_ext_heq (fun a => extObj_vtx f σ a) fun a b m p => ?_
  exact (heq_of_eq ((extData f).lev_gen m.unop.len (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ :
    @Quiver.Hom (Q K m.unop.len) _ (vtx K σ a) (vtx K σ b)))).trans (extψ_heq f _ _)

theorem eta_comp_hcMap_ext : eta K ≫ hcMap (ext f) = f := by
  ext N σ
  exact iota_comp_ext f (n := N.unop.len) σ

end Extension

end StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction
