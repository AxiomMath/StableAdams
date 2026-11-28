module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The inclusion-order rigidification `𝔖 K`: explicit presentation

For a simplicial set `K`, `𝔖 K` is the simplicial category (enriched in `SSet.{u}`) with objects
`K₀` presented, degree by degree, as the quotient of the free category on the *letters* of degree
`m` — tuples `(n, σ ∈ K_n, a, b ∈ T[n], p ∈ T[n](a, b)_m)` from the vertex `σ(a)` to `σ(b)` — by
the relations

* `(σ, a, a, id_a) = id`;
* `(σ, a, b, p) · (σ, b, c, q) = (σ, a, c, p ∪ q)`;
* `(θ^* σ, a, b, p) = (σ, θ a, θ b, θ_* p)` for every ordinal map `θ`.

Here `T[n] = SimplicialThickening (ULift (Fin (n + 1)))` (inclusion-ordered endpoint subsets) is
the retained convention of `StableAdams.SectionedFibrationClassification.Binerve.hcNerve`. The simplicial operators act letterwise;
they preserve the relations, so they descend to the level quotients, which form the hom simplicial
sets of `𝔖 K`. The canonical enriched functors `ι σ : T[n] → 𝔖 K` are the unit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

universe w u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp lid_comp lcomp_id lcomp_assoc Lvl lvlMap)

/-! ### Generic heterogeneous-equality helpers (provenance: RigidificationAdjunction, generic) -/

section HEqHelpers

variable {A : Type w} [EnrichedCategory SSet.{u} A]

/-- Transport of an `m`-simplex of a hom along equalities of the endpoints. -/
def tr {a a' b b' : A} (ha : a = a') (hb : b = b') {m : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj m) :
    (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj m := by
  subst ha hb; exact z

lemma tr_heq {a a' b b' : A} (ha : a = a') (hb : b = b') {m : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj m) : HEq (tr ha hb z) z := by
  subst ha hb; rfl

lemma lid_heq (m : ℕ) {a a' : A} (h : a = a') : HEq (lid m a) (lid m a') := by subst h; rfl

lemma lcomp_heq (m : ℕ) {a b c a' b' c' : A} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)}
    {f' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj (op ⦋m⦌)}
    {g : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋m⦌)}
    {g' : (EnrichedCategory.Hom (V := SSet.{u}) b' c').obj (op ⦋m⦌)}
    (hf : HEq f f') (hg : HEq g g') : HEq (lcomp m f g) (lcomp m f' g') := by
  subst ha hb hc; cases hf; cases hg; rfl

lemma homMap_heq {a b a' b' : A} (ha : a = a') (hb : b = b') {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k)
    {z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj m}
    {z' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj m} (hz : HEq z z') :
    HEq ((EnrichedCategory.Hom (V := SSet.{u}) a b).map φ z)
      ((EnrichedCategory.Hom (V := SSet.{u}) a' b').map φ z') := by
  subst ha hb; cases hz; rfl

lemma eqToHom_app_heq {X Y : SSet.{u}} (h : X = Y) (m : SimplexCategoryᵒᵖ) (z : X.obj m) :
    HEq ((eqToHom h).app m z) z := by subst h; rfl

/-- **Extensionality of enriched functors by heterogeneous equality of all simplices.** -/
lemma enrFun_ext_heq {C : Type*} [EnrichedCategory SSet.{u} C] {G G' : EnrichedFunctor SSet.{u} C A}
    (hobj : ∀ X, G.obj X = G'.obj X)
    (hmap : ∀ (X Y : C) (m : SimplexCategoryᵒᵖ) (z : (EnrichedCategory.Hom (V := SSet.{u}) X Y).obj m),
      HEq ((G.map X Y).app m z) ((G'.map X Y).app m z)) : G = G' := by
  refine EnrichedFunctor.ext SSet.{u} hobj fun X Y => ?_
  ext m z
  exact eq_of_heq ((eqToHom_app_heq _ m _).trans (hmap X Y m z))

lemma heq_id_of_eq {D : Type*} [Category D] {X X' : D} (h : X = X') : HEq (𝟙 X) (𝟙 X') := by
  subst h; rfl

lemma heq_comp {D : Type*} [Category D] {X Y Z X' Y' Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ; cases hf; cases hg; rfl

end HEqHelpers

/-! ### Letters, vertices, the level quivers -/

variable (K : SSet.{u})

/-- The vertex `σ(a) = K(const a)(σ)` of a simplex at an object of `T[n]`. -/
def vtx {n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a.as.down).op σ

/-- The thickened ordinal map `T(θ) : T[n] → T[n']`. -/
abbrev tf {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) :
    EnrichedFunctor SSet.{u} (T.{u} n) (T.{u} n') :=
  SimplicialThickening.functor θ.toOrderHom.uliftMap

variable {K} in
lemma vtx_map {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a : T.{u} n) :
    vtx K (K.map θ.op σ) a = vtx K σ ((tf θ).obj a) := by
  unfold vtx
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  rfl

variable {K} in
lemma vtx_zero (x : K _⦋0⦌) : vtx K x (SimplicialThickening.mk (ULift.up 0)) = x := by
  unfold vtx
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

/-- **Letters of degree `m`**: `(n, σ ∈ K_n, a, b ∈ T[n], p ∈ T[n](a, b)_m)`. -/
structure Letter (m : ℕ) : Type u where
  /-- the dimension of the simplex -/
  n : ℕ
  /-- the simplex -/
  σ : K _⦋n⦌
  /-- source in `T[n]` -/
  a : T.{u} n
  /-- target in `T[n]` -/
  b : T.{u} n
  /-- the `m`-simplex of `T[n](a, b)` -/
  p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)

variable {K}

/-- The source vertex `σ(a)`. -/
abbrev Letter.src {m : ℕ} (l : Letter K m) : K _⦋0⦌ := vtx K l.σ l.a

/-- The target vertex `σ(b)`. -/
abbrev Letter.tgt {m : ℕ} (l : Letter K m) : K _⦋0⦌ := vtx K l.σ l.b

/-- The simplicial operator on a letter: act on the `T[n]`-simplex. -/
def Letter.map {m k : ℕ} (φ : ⦋k⦌ ⟶ ⦋m⦌) (l : Letter K m) : Letter K k :=
  ⟨l.n, l.σ, l.a, l.b, (EnrichedCategory.Hom (V := SSet.{u}) l.a l.b).map φ.op l.p⟩

/-- Push a letter along a simplicial map. -/
def Letter.push {K' : SSet.{u}} (g : K ⟶ K') {m : ℕ} (l : Letter K m) : Letter K' m :=
  ⟨l.n, g.app _ l.σ, l.a, l.b, l.p⟩

variable (K)

/-- The level vertex type (a type synonym of `K₀`, one per degree). -/
def Q (_m : ℕ) : Type u := K _⦋0⦌

instance (m : ℕ) : Quiver (Q K m) where
  Hom x y := {l : Letter K m // l.src = x ∧ l.tgt = y}

/-- The single-letter path. -/
abbrev ofL {m : ℕ} {x y : Q K m} (e : x ⟶ y) :
    (Paths.of (Q K m)).obj x ⟶ (Paths.of (Q K m)).obj y :=
  (Paths.of (Q K m)).map e

/-- **The generating relations** of degree `m`. -/
inductive R (m : ℕ) : HomRel (Paths (Q K m))
  | ident {n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) {x : Q K m} (h : vtx K σ a = x) :
      R m (ofL K (⟨⟨n, σ, a, a, lid m a⟩, h, h⟩ : x ⟶ x)) (𝟙 _)
  | comp {n : ℕ} (σ : K _⦋n⦌) (a b c : T.{u} n)
      (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌))
      (q : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋m⦌)) {x y z : Q K m}
      (hx : vtx K σ a = x) (hy : vtx K σ b = y) (hz : vtx K σ c = z) :
      R m (ofL K (⟨⟨n, σ, a, b, p⟩, hx, hy⟩ : x ⟶ y) ≫ ofL K (⟨⟨n, σ, b, c, q⟩, hy, hz⟩ : y ⟶ z))
        (ofL K (⟨⟨n, σ, a, c, lcomp m p q⟩, hx, hz⟩ : x ⟶ z))
  | reidx {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a b : T.{u} n)
      (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋m⦌)) {x y : Q K m}
      (h1 : vtx K (K.map θ.op σ) a = x ∧ vtx K (K.map θ.op σ) b = y)
      (h2 : vtx K σ ((tf θ).obj a) = x ∧ vtx K σ ((tf θ).obj b) = y) :
      R m (ofL K (⟨⟨n, K.map θ.op σ, a, b, p⟩, h1⟩ : x ⟶ y))
        (ofL K (⟨⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩, h2⟩ : x ⟶ y))

/-- **The level category `𝔖 K_m`**. -/
abbrev C (m : ℕ) : Type u := CategoryTheory.Quotient (R K m)

/-- The object `x` of the level category. -/
abbrev mkO (m : ℕ) (x : K _⦋0⦌) : C K m := ⟨(x : Q K m)⟩

variable {K}

/-- The class of a single letter. -/
abbrev gen {m : ℕ} {x y : Q K m} (e : x ⟶ y) : mkO K m x ⟶ mkO K m y :=
  (Quotient.functor (R K m)).map (ofL K e)

/-- Induction principle for morphisms of a level category. -/
lemma C.induction {m : ℕ} (P : ∀ {X Y : C K m}, (X ⟶ Y) → Prop)
    (hid : ∀ x : Q K m, P (𝟙 (mkO K m x)))
    (hcomp : ∀ {x y z : Q K m} (f : mkO K m x ⟶ mkO K m y) (e : y ⟶ z), P f → P (f ≫ gen e)) :
    ∀ {X Y : C K m} (f : X ⟶ Y), P f := by
  refine Quotient.induction (R K m) (P := P) ?_
  intro x y f
  induction f using Paths.induction with
  | id => exact hid _
  | comp p q ih => exact (Quotient.functor (R K m)).map_comp p ((Paths.of _).map q) ▸ hcomp _ q ih

/-- **Heterogeneous extensionality** for two functors out of a level category. -/
lemma C.map_heq {m : ℕ} {D : Type*} [Category D] (F₁ F₂ : C K m ⥤ D)
    (hobj : ∀ X, F₁.obj X = F₂.obj X)
    (hgen : ∀ (x y : Q K m) (e : x ⟶ y), HEq (F₁.map (gen e)) (F₂.map (gen e))) :
    ∀ {X Y : C K m} (f : X ⟶ Y), HEq (F₁.map f) (F₂.map f) := by
  refine C.induction (fun {X Y} f => HEq (F₁.map f) (F₂.map f)) ?_ ?_
  · intro x
    rw [F₁.map_id, F₂.map_id]
    exact heq_id_of_eq (hobj _)
  · intro x y z f e ih
    rw [F₁.map_comp, F₂.map_comp]
    exact heq_comp (hobj _) (hobj _) (hobj _) ih (hgen y z e)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction
