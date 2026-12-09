module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The total operator bar `T_𝒟 X` over the nerve of the tag category

A **degreewise tagged operator category** `D` over an ordinary category `B` (`DegCat B`) gives, in every simplicial
degree `q`, sets of operators `D.H q a b` with identities, composition, simplicial restriction `res θ`, and a tag
`tag : D.H q a b → (a ⟶ b)` to `B`, all compatible. A **module** `X` (`DMod D`) is a family of simplicial sets
`X a` with simplicial, unital, associative actions. (The Barratt–Eccles operator category `𝒟` over `Fin_*` and the
discrete `ℱ` are instances.)

For each degree `q`, `X_q : Lev D q ⥤ Type` and its category of elements `El X q`. The bar
`B_q(*, D, X)_r = ∐_{a_0 → ⋯ → a_q} D_r(a_{q-1}, a_q) × ⋯ × D_r(a_0, a_1) × X(a_0)_r` is exactly the nerve of
`El X r` in degree `q` (a string of elements is determined by `x ∈ X(a_0)` and the operators). The inner simplicial
structure is restriction (`elMap`). **`TBar X`** is the diagonal, and **`tproj X : TBar X → N B`** forgets the
operation parameters and the initial value through the tags.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

/-- **A degreewise tagged operator category** over `B`. -/
structure DegCat (B : Type u) [Category.{u} B] where
  /-- the `q`-simplices of the operator space `D(a, b)` -/
  H : ℕ → B → B → Type u
  /-- simplicial restriction -/
  res : ∀ {p q : ℕ} {a b : B}, (⦋p⦌ ⟶ ⦋q⦌) → H q a b → H p a b
  /-- identities -/
  ident : ∀ (q : ℕ) (a : B), H q a a
  /-- composition -/
  comp : ∀ {q : ℕ} {a b c : B}, H q a b → H q b c → H q a c
  /-- the tag in `B` -/
  tag : ∀ {q : ℕ} {a b : B}, H q a b → (a ⟶ b)
  id_comp : ∀ {q : ℕ} {a b : B} (f : H q a b), comp (ident q a) f = f
  comp_id : ∀ {q : ℕ} {a b : B} (f : H q a b), comp f (ident q b) = f
  assoc : ∀ {q : ℕ} {a b c d : B} (f : H q a b) (g : H q b c) (h : H q c d),
    comp (comp f g) h = comp f (comp g h)
  res_id : ∀ {q : ℕ} {a b : B} (f : H q a b), res (𝟙 _) f = f
  res_comp : ∀ {p q r : ℕ} {a b : B} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋r⦌) (f : H r a b),
    res (θ ≫ θ') f = res θ (res θ' f)
  res_ident : ∀ {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (a : B), res θ (ident q a) = ident p a
  res_comp_hom : ∀ {p q : ℕ} {a b c : B} (θ : ⦋p⦌ ⟶ ⦋q⦌) (f : H q a b) (g : H q b c),
    res θ (comp f g) = comp (res θ f) (res θ g)
  tag_res : ∀ {p q : ℕ} {a b : B} (θ : ⦋p⦌ ⟶ ⦋q⦌) (f : H q a b), tag (res θ f) = tag f
  tag_ident : ∀ (q : ℕ) (a : B), tag (ident q a) = 𝟙 a
  tag_comp : ∀ {q : ℕ} {a b c : B} (f : H q a b) (g : H q b c), tag (comp f g) = tag f ≫ tag g

variable {B : Type u} [Category.{u} B] (D : DegCat B)

/-- The degree-`q` category of `D` (objects of `B`). -/
@[nolint unusedArguments]
def Lev (_D : DegCat B) (_q : ℕ) : Type u := B

instance (q : ℕ) : Category.{u} (Lev D q) where
  Hom a b := D.H q a b
  id a := D.ident q a
  comp f g := D.comp f g
  id_comp f := D.id_comp f
  comp_id f := D.comp_id f
  assoc f g h := D.assoc f g h

/-- The tag functor `Lev D q ⥤ B`. -/
def tagF (q : ℕ) : Lev D q ⥤ B where
  obj a := (a : B)
  map f := D.tag f
  map_id a := D.tag_ident q a
  map_comp f g := D.tag_comp f g

/-- **A module over `D`**: simplicial sets with simplicial, unital, associative actions. -/
structure DMod where
  /-- the values -/
  X : B → SSet.{u}
  /-- the action in degree `q` -/
  act : ∀ {q : ℕ} {a b : B}, D.H q a b → (X a).obj (op ⦋q⦌) → (X b).obj (op ⦋q⦌)
  act_natural : ∀ {p q : ℕ} {a b : B} (θ : ⦋p⦌ ⟶ ⦋q⦌) (f : D.H q a b) (x : (X a).obj (op ⦋q⦌)),
    act (D.res θ f) ((X a).map θ.op x) = (X b).map θ.op (act f x)
  act_ident : ∀ {q : ℕ} {a : B} (x : (X a).obj (op ⦋q⦌)), act (D.ident q a) x = x
  act_comp : ∀ {q : ℕ} {a b c : B} (f : D.H q a b) (g : D.H q b c) (x : (X a).obj (op ⦋q⦌)),
    act (D.comp f g) x = act g (act f x)

variable {D} (X : DMod D)

/-- `X` in degree `q`, a functor `Lev D q ⥤ Type`. -/
def Xq (q : ℕ) : Lev D q ⥤ Type u where
  obj a := (X.X a).obj (op ⦋q⦌)
  map f := TypeCat.ofHom (X.act f)
  map_id a := by ext x; exact X.act_ident x
  map_comp f g := by ext x; exact X.act_comp f g x

/-- The category of elements of `X` in degree `q`. -/
abbrev El (q : ℕ) := (Xq X q).Elements

/-- Restriction of elements along `θ : ⦋p⦌ ⟶ ⦋q⦌`. -/
def elMap {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) : El X q ⥤ El X p where
  obj e := (Xq X p).elementsMk e.1 ((X.X e.1).map θ.op e.2)
  map {e e'} f := ⟨D.res θ f.1,
    (X.act_natural θ f.1 e.2).trans (congrArg (fun y => (X.X e'.1).map θ.op y) f.2)⟩
  map_id e := Functor.Elements.Hom.ext (D.res_ident θ e.1)
  map_comp f g := Functor.Elements.Hom.ext (D.res_comp_hom θ f.1 g.1)

lemma eqToHom_val {q : ℕ} {e e' : El X q} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h; rfl

lemma elMap_id (q : ℕ) : elMap X (𝟙 ⦋q⦌) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun e => congrArg ((Xq X q).elementsMk e.1) (by
      change (X.X e.1).map (𝟙 (op ⦋q⦌)) e.2 = e.2
      simp only [CategoryTheory.Functor.map_id]
      rfl))
    fun e e' f => by
      apply Functor.Elements.Hom.ext
      erw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, eqToHom_val, eqToHom_val]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact D.res_id _

lemma elMap_comp {p q r : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋r⦌) :
    elMap X (θ ≫ θ') = elMap X θ' ⋙ elMap X θ :=
  CategoryTheory.Functor.ext (fun e => congrArg ((Xq X p).elementsMk e.1) (by
      change (X.X e.1).map (θ ≫ θ').op e.2 = (X.X e.1).map θ.op ((X.X e.1).map θ'.op e.2)
      simp only [op_comp, CategoryTheory.Functor.map_comp]
      rfl))
    fun e e' f => by
      apply Functor.Elements.Hom.ext
      erw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, eqToHom_val, eqToHom_val]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact D.res_comp θ θ' _

/-- **The bar bisimplicial set** `r ↦ N(El X r)`: outer degree the nerve, inner degree restriction. -/
def bar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj r := nerve (El X r.unop.len)
  map {r r'} θ := nerveMap (elMap X θ.unop)
  map_id r := by
    change nerveMap (elMap X (𝟙 r.unop)) = _
    rw [show (𝟙 r.unop : ⦋r.unop.len⦌ ⟶ ⦋r.unop.len⦌) = 𝟙 ⦋r.unop.len⦌ from rfl, elMap_id]
    rfl
  map_comp {r r' r''} θ θ' := by
    change nerveMap (elMap X (θ'.unop ≫ θ.unop)) = nerveMap (elMap X θ.unop) ≫ nerveMap (elMap X θ'.unop)
    rw [elMap_comp]
    rfl

/-- **The total operator bar `T_D X`**, the diagonal of `bar X`. -/
def TBar : SSet.{u} := StableAdams.GammaSpaceHomotopyTheory.diagonal (bar X)

/-- The forgetful functor `El X q ⥤ B` (to the tag of every operator). -/
def elTag (q : ℕ) : El X q ⥤ B := CategoryOfElements.π (Xq X q) ⋙ tagF D q

lemma elMap_elTag {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) : elMap X θ ⋙ elTag X p = elTag X q :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact D.tag_res θ f.1

/-- **The projection `T_D X → N B`**, forgetting operation parameters and the initial value. -/
def tproj : TBar X ⟶ nerve B where
  app r := (nerveMap (elTag X r.unop.len)).app r
  naturality {r r'} θ := by
    ext σ
    change (nerveMap (elTag X r'.unop.len)).app r'
        ((nerveMap (elMap X θ.unop)).app r' ((nerve (El X r.unop.len)).map θ σ)) =
      (nerve B).map θ ((nerveMap (elTag X r.unop.len)).app r σ)
    rw [← NatTrans.naturality_apply (nerveMap (elTag X r.unop.len)) θ σ]
    change (nerveMap (elMap X θ.unop ⋙ elTag X r'.unop.len)).app r' _ = _
    rw [elMap_elTag]

end StableAdams.SectionedFibrationClassification.OpRec
