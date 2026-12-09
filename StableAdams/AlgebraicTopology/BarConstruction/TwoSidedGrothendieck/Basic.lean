module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The two-sided Grothendieck construction, its bar and lift grids

For strict functors
`F : Wᵒᵖ ⥤ Cat` and `G : W ⥤ Cat`:

* `TwoSided F G` (`𝒬(F, W, G)`): objects `(A, w, B)` with `A ∈ F(w)`, `B ∈ G(w)`; a morphism to
  `(A', w', B')` is `(u : w ⟶ w', a : A ⟶ F(u) A', b : G(u) B ⟶ B')`; the composite of `(u, a, b)`
  and `(v, a', b')` has components `v ∘ u`, `F(u)(a') ∘ a`, `b' ∘ G(v)(b)` (with the strict
  functor-law identifications), identities are identities; the category laws are proved;
* `proj : TwoSided F G ⥤ W` remembers `w, u`;
* `bar F G : SimplexCategoryᵒᵖ ⥤ SSet`, the two-sided bar
  `E_{n,m} = ∐_{w₀ → ⋯ → w_n} N F(w_n)_m × N G(w₀)_m`: the outer operators restrict the base
  chain, applying `G` to the arrow `w₀ → w_{θ 0}` and `F` to the arrow `w_{θ n'} → w_n` (so the first
  face applies `G` to the first base arrow, the last face applies `F` to the last one, the others
  compose, and degeneracies insert identities); inner operators act on both nerves;
* `Lifts π c`, `liftGrid π n` (`𝓛_n(π)`): for any `π : Q ⥤ W` and an `n`-chain `c` of `W`, the
  category of lifts of `c` to `Q`, with arrows the natural transformations over identities, and the
  disjoint union `𝓛_n(π) = Σ_c Lifts π c`; `liftRestrict θ` makes `𝓛_•(π)` a simplicial category
  (`liftRestrict_id`, `liftRestrict_comp`), and `D_{n,m} = N 𝓛_n(π)_m` are the commuting grids.

No nerve comparison is asserted.
-/

open CategoryTheory Opposite Simplicial

universe v u v₁ u₁

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable {W : Type u} [Category.{v} W] (F : Wᵒᵖ ⥤ Cat.{v₁, u₁}) (G : W ⥤ Cat.{v₁, u₁})

/-- Objects `(A, w, B)` of `𝒬(F, W, G)`. -/
structure Obj where
  w : W
  A : F.obj (op w)
  B : G.obj w

variable {F G}

/-- Morphisms `(u, a, b)`. -/
@[ext]
structure Hom (X Y : Obj F G) where
  u : X.w ⟶ Y.w
  a : X.A ⟶ (F.map u.op).toFunctor.obj Y.A
  b : (G.map u).toFunctor.obj X.B ⟶ Y.B

lemma hom_ext' {X Y : Obj F G} (f g : Hom X Y) (hu : f.u = g.u)
    (ha : f.a ≫ eqToHom (by rw [hu]) = g.a) (hb : eqToHom (by rw [hu]) ≫ f.b = g.b) : f = g := by
  cases f; cases g
  dsimp at hu
  subst hu
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ha hb
  subst ha hb
  rfl

lemma F_id_obj (w : W) (A : F.obj (op w)) : (F.map (𝟙 w).op).toFunctor.obj A = A := by
  simp

lemma G_id_obj (w : W) (B : G.obj w) : (G.map (𝟙 w)).toFunctor.obj B = B := by
  simp

lemma F_comp_obj {w w' w'' : W} (u : w ⟶ w') (v : w' ⟶ w'') (A : F.obj (op w'')) :
    (F.map u.op).toFunctor.obj ((F.map v.op).toFunctor.obj A) =
      (F.map (u ≫ v).op).toFunctor.obj A := by
  simp

lemma G_comp_obj {w w' w'' : W} (u : w ⟶ w') (v : w' ⟶ w'') (B : G.obj w) :
    (G.map (u ≫ v)).toFunctor.obj B = (G.map v).toFunctor.obj ((G.map u).toFunctor.obj B) := by
  simp

/-- The identity `(1, 1, 1)`. -/
def Hom.id (X : Obj F G) : Hom X X where
  u := 𝟙 X.w
  a := eqToHom (F_id_obj X.w X.A).symm
  b := eqToHom (G_id_obj X.w X.B)

/-- The composite `(v u, F(u)(a') a, b' G(v)(b))`. -/
def Hom.comp {X Y Z : Obj F G} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  u := f.u ≫ g.u
  a := f.a ≫ (F.map f.u.op).toFunctor.map g.a ≫ eqToHom (F_comp_obj f.u g.u Z.A)
  b := eqToHom (G_comp_obj f.u g.u X.B) ≫ (G.map g.u).toFunctor.map f.b ≫ g.b

attribute [local simp] eqToHom_map

lemma F_map_comp_hom {w w' w'' : W} (u : w ⟶ w') (v : w' ⟶ w'') {A A' : F.obj (op w'')}
    (x : A ⟶ A') :
    (F.map (u ≫ v).op).toFunctor.map x = eqToHom (F_comp_obj u v A).symm ≫
      (F.map u.op).toFunctor.map ((F.map v.op).toFunctor.map x) ≫ eqToHom (F_comp_obj u v A') := by
  have h : (F.map (u ≫ v).op).toFunctor = (F.map v.op).toFunctor ⋙ (F.map u.op).toFunctor := by
    rw [op_comp, F.map_comp]; rfl
  rw [Functor.congr_hom h x]
  simp

lemma G_map_comp_hom {w w' w'' : W} (u : w ⟶ w') (v : w' ⟶ w'') {B B' : G.obj w} (y : B ⟶ B') :
    (G.map (u ≫ v)).toFunctor.map y = eqToHom (G_comp_obj u v B) ≫
      (G.map v).toFunctor.map ((G.map u).toFunctor.map y) ≫ eqToHom (G_comp_obj u v B').symm := by
  have h : (G.map (u ≫ v)).toFunctor = (G.map u).toFunctor ⋙ (G.map v).toFunctor := by
    rw [G.map_comp]; rfl
  rw [Functor.congr_hom h y]
  simp

lemma F_map_id_hom (w : W) {A A' : F.obj (op w)} (x : A ⟶ A') :
    (F.map (𝟙 w).op).toFunctor.map x =
      eqToHom (F_id_obj w A) ≫ x ≫ eqToHom (F_id_obj w A').symm := by
  have h : (F.map (𝟙 w).op).toFunctor = 𝟭 _ := by rw [op_id, F.map_id]; rfl
  rw [Functor.congr_hom h x]
  simp

lemma G_map_id_hom (w : W) {B B' : G.obj w} (y : B ⟶ B') :
    (G.map (𝟙 w)).toFunctor.map y = eqToHom (G_id_obj w B) ≫ y ≫ eqToHom (G_id_obj w B').symm := by
  have h : (G.map (𝟙 w)).toFunctor = 𝟭 _ := by rw [G.map_id]; rfl
  rw [Functor.congr_hom h y]
  simp

variable (F G) in
/-- **The two-sided Grothendieck construction `𝒬(F, W, G)`.** -/
instance category : Category (Obj F G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by
    refine hom_ext' _ _ (Category.id_comp _) ?_ ?_
    · simp only [Hom.comp, Hom.id, F_map_id_hom, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [Hom.comp, Hom.id, Category.assoc, eqToHom_trans, eqToHom_map,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  comp_id f := by
    refine hom_ext' _ _ (Category.comp_id _) ?_ ?_
    · simp only [Hom.comp, Hom.id, Category.assoc, eqToHom_trans, eqToHom_map,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [Hom.comp, Hom.id, G_map_id_hom, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  assoc f g h := by
    refine hom_ext' _ _ (Category.assoc _ _ _) ?_ ?_
    · simp only [Hom.comp, F_map_comp_hom, Functor.map_comp, eqToHom_map, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc]
      erw [eqToHom_refl, Category.id_comp, eqToHom_trans]
    · simp only [Hom.comp, G_map_comp_hom, Functor.map_comp, eqToHom_map, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp] lemma comp_u {X Y Z : Obj F G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.u (f ≫ g) = Hom.u f ≫ Hom.u g := rfl

@[simp] lemma id_u (X : Obj F G) : Hom.u (𝟙 X) = 𝟙 X.w := rfl

lemma comp_a {X Y Z : Obj F G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.a (f ≫ g) = Hom.a f ≫ (F.map (Hom.u f).op).toFunctor.map (Hom.a g) ≫
      eqToHom (F_comp_obj _ _ Z.A) := rfl

lemma comp_b {X Y Z : Obj F G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.b (f ≫ g) = eqToHom (G_comp_obj _ _ X.B) ≫ (G.map (Hom.u g)).toFunctor.map (Hom.b f) ≫
      Hom.b g := rfl

variable (F G) in
/-- **The projection `π : 𝒬(F, W, G) ⥤ W`**, remembering `w, u`. -/
def proj : Obj F G ⥤ W where
  obj X := X.w
  map f := Hom.u f

/-! ### The two-sided bar `E_{n,m}` -/

section Bar

variable (F G)

/-- The arrow `w_{θ n'} ⟶ w_n` of a chain. -/
def lastArr {n n' : ℕ} (σ : ComposableArrows W n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    σ.obj (θ.toOrderHom (Fin.last n')) ⟶ σ.obj (Fin.last n) :=
  σ.map (homOfLE (Fin.le_last _))

/-- The arrow `w₀ ⟶ w_{θ 0}` of a chain. -/
def firstArr {n n' : ℕ} (σ : ComposableArrows W n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    σ.obj 0 ⟶ σ.obj (θ.toOrderHom 0) :=
  σ.map (homOfLE (Fin.zero_le _))

/-- The restriction of a chain along `θ`. -/
abbrev restr {C : Type*} [Category C] {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (σ : ComposableArrows C n) : ComposableArrows C n' :=
  (SimplexCategory.toCat.map θ).toFunctor ⋙ σ

/-- `E_{n,m} = ∐_{w₀ → ⋯ → w_n} N F(w_n)_m × N G(w₀)_m`. -/
def E (n m : ℕ) : Type (max u v u₁ v₁) :=
  Σ σ : ComposableArrows W n,
    ComposableArrows (F.obj (op (σ.obj (Fin.last n)))) m × ComposableArrows (G.obj (σ.obj 0)) m

variable {F G}

/-- The inner operators: act on both categorical nerves. -/
def innerMap {n m m' : ℕ} (θ : SimplexCategory.mk m' ⟶ SimplexCategory.mk m) (e : E F G n m) :
    E F G n m' :=
  ⟨e.1, restr θ e.2.1, restr θ e.2.2⟩

/-- The outer operators: restrict the base chain, apply `F` to `w_{θ n'} → w_n` and `G` to
`w₀ → w_{θ 0}`. -/
def outerMap {n n' m : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) (e : E F G n m) :
    E F G n' m :=
  ⟨restr θ e.1, e.2.1 ⋙ (F.map (lastArr e.1 θ).op).toFunctor,
    e.2.2 ⋙ (G.map (firstArr e.1 θ)).toFunctor⟩

lemma lastArr_id {n : ℕ} (σ : ComposableArrows W n) :
    lastArr σ (𝟙 (SimplexCategory.mk n)) = 𝟙 _ := σ.map_id _

lemma firstArr_id {n : ℕ} (σ : ComposableArrows W n) :
    firstArr σ (𝟙 (SimplexCategory.mk n)) = 𝟙 _ := σ.map_id _

lemma outerMap_id {n m : ℕ} (e : E F G n m) : outerMap (𝟙 (SimplexCategory.mk n)) e = e := by
  rcases e with ⟨σ, x, y⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · change x ⋙ (F.map (lastArr σ (𝟙 _)).op).toFunctor = x
    rw [lastArr_id]; erw [op_id, F.map_id]; rfl
  · change y ⋙ (G.map (firstArr σ (𝟙 _))).toFunctor = y
    rw [firstArr_id]; erw [G.map_id]; rfl

lemma lastArr_comp {n n' n'' : ℕ} (σ : ComposableArrows W n)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    lastArr σ (θ' ≫ θ) = lastArr (restr θ σ) θ' ≫ lastArr σ θ := by
  unfold lastArr
  change σ.map _ = σ.map _ ≫ σ.map _
  erw [← σ.map_comp]; rfl

lemma firstArr_comp {n n' n'' : ℕ} (σ : ComposableArrows W n)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    firstArr σ (θ' ≫ θ) = firstArr σ θ ≫ firstArr (restr θ σ) θ' := by
  unfold firstArr
  change σ.map _ = σ.map _ ≫ σ.map _
  erw [← σ.map_comp]; rfl

lemma outerMap_comp {n n' n'' m : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') (e : E F G n m) :
    outerMap (θ' ≫ θ) e = outerMap θ' (outerMap θ e) := by
  rcases e with ⟨σ, x, y⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · change x ⋙ (F.map (lastArr σ (θ' ≫ θ)).op).toFunctor =
      (x ⋙ (F.map (lastArr σ θ).op).toFunctor) ⋙ (F.map (lastArr (restr θ σ) θ').op).toFunctor
    rw [lastArr_comp]; erw [op_comp, F.map_comp]; rfl
  · change y ⋙ (G.map (firstArr σ (θ' ≫ θ))).toFunctor =
      (y ⋙ (G.map (firstArr σ θ)).toFunctor) ⋙ (G.map (firstArr (restr θ σ) θ')).toFunctor
    rw [firstArr_comp]; erw [G.map_comp]; rfl

variable (F G)

/-- Column `n` of the two-sided bar, a simplicial set in the inner variable. -/
def barCol (n : ℕ) : SSet.{max u v u₁ v₁} where
  obj m := E F G n m.unop.len
  map θ := TypeCat.ofHom (innerMap θ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The two-sided bar** `E : Δᵒᵖ ⥤ sSet`, `E_{n,m}`; inner and outer operators commute. -/
def bar : SimplexCategoryᵒᵖ ⥤ SSet.{max u v u₁ v₁} where
  obj n := barCol F G n.unop.len
  map θ :=
    { app := fun _ => TypeCat.ofHom (outerMap θ.unop)
      naturality := fun _ _ _ => rfl }
  map_id n := by
    ext m e
    exact outerMap_id e
  map_comp θ θ' := by
    ext m e
    exact outerMap_comp θ.unop θ'.unop e

end Bar

/-! ### Lift grids `𝓛_n(π)` -/

section Lifts

variable {Q : Type u₁} [Category.{v₁} Q] (π : Q ⥤ W)

/-- Lifts of an `n`-chain `c` of `W` to `Q`: chains `c̃` of `Q` with `c̃ ⋙ π = c`. -/
def LiftObj {n : ℕ} (c : ComposableArrows W n) : Type (max u₁ v₁) :=
  {c' : ComposableArrows Q n // c' ⋙ π = c}

/-- Arrows of lifts: natural transformations projecting to identities at every vertex. -/
def LiftHom {n : ℕ} {c : ComposableArrows W n} (X Y : LiftObj π c) : Type v₁ :=
  {α : X.1 ⟶ Y.1 // ∀ i, π.map (α.app i) = eqToHom (by
    rw [← Functor.comp_obj, ← Functor.comp_obj, X.2, Y.2])}

/-- **The category of lifts of `c`.** -/
instance liftCategory {n : ℕ} (c : ComposableArrows W n) : Category.{v₁} (LiftObj π c) where
  Hom := LiftHom π
  id X := ⟨𝟙 X.1, fun i => by simp⟩
  comp α β := ⟨α.1 ≫ β.1, fun i => by
    rw [NatTrans.comp_app, π.map_comp, α.2 i, β.2 i, eqToHom_trans]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- **`𝓛_n(π)`**, the disjoint union over actual `n`-chains `c` of their categories of lifts. -/
abbrev liftGrid (n : ℕ) : Type (max u v u₁ v₁) := Σ c : ComposableArrows W n, LiftObj π c

/-- Restriction of lifts along `θ : [n'] ⟶ [n]`. -/
def liftRestrictObj {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    {c : ComposableArrows W n} (X : LiftObj π c) : LiftObj π (restr θ c) :=
  ⟨restr θ X.1, by
    exact (Functor.assoc _ _ _).trans (congrArg (Functor.comp _) X.2)⟩

/-- Restriction of arrows of lifts. -/
def liftRestrictHom {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    {c : ComposableArrows W n} {X Y : LiftObj π c} (α : X ⟶ Y) :
    liftRestrictObj π θ X ⟶ liftRestrictObj π θ Y :=
  ⟨Functor.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor α.1, fun i =>
    (α.2 _).trans (by rfl)⟩

/-- **The restriction functors** `𝓛_n(π) ⥤ 𝓛_{n'}(π)` (on each summand), making `𝓛_•(π)` a
simplicial category. -/
def liftRestrict {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (c : ComposableArrows W n) : LiftObj π c ⥤ LiftObj π (restr θ c) where
  obj := liftRestrictObj π θ
  map := liftRestrictHom π θ
  map_id _ := rfl
  map_comp _ _ := rfl

lemma liftRestrict_id {n : ℕ} (c : ComposableArrows W n) :
    liftRestrict π (𝟙 (SimplexCategory.mk n)) c = 𝟭 _ := rfl

lemma liftRestrict_comp {n n' n'' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') (c : ComposableArrows W n) :
    liftRestrict π (θ' ≫ θ) c = liftRestrict π θ c ⋙ liftRestrict π θ' (restr θ c) := rfl

/-- **`D_{n,m} = N 𝓛_n(π)_m`**: on the summand of `c`, commuting `(n+1) × (m+1)` grids in `Q` with
vertical arrows over identities. -/
abbrev D (n m : ℕ) : Type (max u v u₁ v₁) :=
  Σ c : ComposableArrows W n, ComposableArrows (LiftObj π c) m

end Lifts

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided
