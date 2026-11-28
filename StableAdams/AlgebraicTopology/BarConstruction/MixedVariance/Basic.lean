module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The mixed-variance category `Z(K)` of a bifunctor

For small `S`, `T` and
`K : Sᵒᵖ × T ⥤ Type`:

* `ZCat K`: objects `(s, t, x)`, `x ∈ K(s, t)`; arrows `(a : s → s', b : t → t')` with
  `K(1, b) x = K(a, 1) x'` (`ZHom`), composition and identities componentwise;
* `Ecov K : T ⥤ Cat`, `E_t = ∫_{Sᵒᵖ} K(-, t)` (an arrow `(s, x) → (s', x')` is `a : s' → s` with
  `x' = K(a, 1) x`), covariant in `t` by `x ↦ K(1, b) x`; `Hfun K = Eᵒᵖ`;
* `ZG K : Z(K) ⥤ ∫_T H` and `EG K : ∫_{Sᵒᵖ × T} K ⥤ ∫_T E`, equivalences (bijective on objects,
  fully faithful): the Grothendieck construction of `H` is `Z(K)`, that of `E` is the product
  element category.
-/

open CategoryTheory Opposite

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ

variable {S T : Type w} [SmallCategory S] [SmallCategory T] (K : Sᵒᵖ × T ⥤ Type w)

/-! ### Two commuting actions -/

/-- `K(1, b) x`. -/
abbrev act1 {s : S} {t t' : T} (b : t ⟶ t') (x : K.obj (op s, t)) : K.obj (op s, t') :=
  K.map ((𝟙 (op s), b) : (op s, t) ⟶ (op s, t')) x

/-- `K(a, 1) x`. -/
abbrev act2 {s s' : S} {t : T} (a : s ⟶ s') (x : K.obj (op s', t)) : K.obj (op s, t) :=
  K.map ((a.op, 𝟙 t) : (op s', t) ⟶ (op s, t)) x

lemma act1_act2 {s s' : S} {t t' : T} (a : s ⟶ s') (b : t ⟶ t') (x : K.obj (op s', t)) :
    act1 K b (act2 K a x) = act2 K a (act1 K b x) := by
  simp only [act1, act2, ← Functor.map_comp_apply, prod_comp, Category.id_comp,
    Category.comp_id]

lemma act1_comp {s : S} {t t' t'' : T} (b : t ⟶ t') (b' : t' ⟶ t'') (x : K.obj (op s, t)) :
    act1 K (b ≫ b') x = act1 K b' (act1 K b x) := by
  simp only [act1, ← Functor.map_comp_apply, prod_comp, Category.id_comp]

lemma act2_comp {s s' s'' : S} {t : T} (a : s ⟶ s') (a' : s' ⟶ s'') (x : K.obj (op s'', t)) :
    act2 K (a ≫ a') x = act2 K a (act2 K a' x) := by
  simp only [act2, ← Functor.map_comp_apply, prod_comp, Category.id_comp, op_comp]

lemma act1_id {s : S} {t : T} (x : K.obj (op s, t)) : act1 K (𝟙 t) x = x := by
  show K.map (𝟙 (op s, t)) x = x
  exact Functor.map_id_apply _ _ _

lemma act2_id {s : S} {t : T} (x : K.obj (op s, t)) : act2 K (𝟙 s) x = x := by
  show K.map (𝟙 (op s, t)) x = x
  exact Functor.map_id_apply _ _ _

/-! ### The category `Z(K)` -/

/-- Objects `(s, t, x)` of `Z(K)`. -/
structure ZObj where
  s : S
  t : T
  x : K.obj (op s, t)

variable {K}

/-- Arrows `(a, b)` of `Z(K)`: `K(1, b) x = K(a, 1) x'`. -/
@[ext]
structure ZHom (P Q : ZObj K) where
  a : P.s ⟶ Q.s
  b : P.t ⟶ Q.t
  w : act1 K b P.x = act2 K a Q.x

instance : Category (ZObj K) where
  Hom := ZHom
  id P := ⟨𝟙 _, 𝟙 _, by rw [act1_id, act2_id]⟩
  comp f g := ⟨f.a ≫ g.a, f.b ≫ g.b, by
    rw [act1_comp, f.w, act1_act2, g.w, act2_comp]⟩
  id_comp _ := ZHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := ZHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := ZHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[simp] lemma ZHom.id_a (P : ZObj K) : (𝟙 P : ZHom P P).a = 𝟙 _ := rfl
@[simp] lemma ZHom.id_b (P : ZObj K) : (𝟙 P : ZHom P P).b = 𝟙 _ := rfl
@[simp] lemma ZHom.comp_a {P Q R : ZObj K} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g : ZHom P R).a = (f : ZHom P Q).a ≫ (g : ZHom Q R).a := rfl
@[simp] lemma ZHom.comp_b {P Q R : ZObj K} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g : ZHom P R).b = (f : ZHom P Q).b ≫ (g : ZHom Q R).b := rfl

lemma ZHom.ext' {P Q : ZObj K} {f g : P ⟶ Q} (ha : (f : ZHom P Q).a = (g : ZHom P Q).a)
    (hb : (f : ZHom P Q).b = (g : ZHom P Q).b) : f = g := ZHom.ext ha hb

/-! ### The fiberwise element categories -/

variable (K)

/-- `t ↦ K(-, t)`. -/
abbrev Kfl : T ⥤ (Sᵒᵖ ⥤ Type w) := (Functor.curry.obj K).flip

/-- **`E : T ⥤ Cat`, `E_t = ∫_{Sᵒᵖ} K(-, t)`**, covariant through `x ↦ K(1, b) x`. -/
def Ecov : T ⥤ Cat.{w, w} := Kfl K ⋙ Functor.elementsFunctor

/-- **`H = Eᵒᵖ`**. -/
def Hfun : T ⥤ Cat.{w, w} := Ecov K ⋙ Cat.opFunctor

variable {K}

lemma eqToHom_val {C : Type*} [Category C] {G : C ⥤ Type w} {P Q : G.Elements} (h : P = Q) :
    (eqToHom h).1 = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h; rfl

lemma eqToHom_op_val {C : Type*} [Category C] {G : C ⥤ Type w} {P Q : (G.Elements)ᵒᵖ}
    (h : P = Q) :
    (eqToHom h).unop.1 = eqToHom (congrArg (fun R : (G.Elements)ᵒᵖ => R.unop.1) h).symm := by
  subst h; rfl

/-! ### Arrows of `∫_T H` by their underlying `S`-arrows -/

/-- The underlying arrow `s' ⟶ s` (in `Sᵒᵖ`) of the fiber of an arrow of `∫_T H`. -/
abbrev fv {X Y : Grothendieck (Hfun K)} (f : X ⟶ Y) : Y.fiber.unop.1 ⟶ X.fiber.unop.1 :=
  (f.fiber.unop).1

lemma groth_ext {X Y : Grothendieck (Hfun K)} (f g : X ⟶ Y) (hb : f.base = g.base)
    (hv : fv f = fv g) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  simp only at hb
  subst hb
  congr
  apply Quiver.Hom.unop_inj
  exact Functor.Elements.hom_ext hv

lemma fv_id (X : Grothendieck (Hfun K)) : fv (𝟙 X) = 𝟙 _ := by
  change ((eqToHom (by simp) :
    ((Hfun K).map (𝟙 X.base)).toFunctor.obj X.fiber ⟶ X.fiber).unop).1 = _
  erw [eqToHom_op_val]
  exact eqToHom_refl _ _

lemma fv_comp {X Y Z : Grothendieck (Hfun K)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fv (f ≫ g) = fv g ≫ fv f := by
  change ((eqToHom _ ≫ ((Hfun K).map g.base).toFunctor.map f.fiber ≫ g.fiber).unop).1 = _
  erw [unop_comp, unop_comp, CategoryOfElements.comp_val, CategoryOfElements.comp_val,
    eqToHom_op_val]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-! ### `Z(K)` is the Grothendieck construction of `H` -/

/-- The object of `∫_T H` attached to `(s, t, x)`. -/
def zgObj (P : ZObj K) : Grothendieck (Hfun K) :=
  ⟨P.t, op (((Kfl K).obj P.t).elementsMk (op P.s) P.x)⟩

/-- The fiber arrow of `(a, b)`. -/
def zgFiber {P Q : ZObj K} (f : ZHom P Q) :
    ((Hfun K).map f.b).toFunctor.obj (zgObj P).fiber ⟶ (zgObj Q).fiber :=
  Quiver.Hom.op (Functor.Elements.homMk (F := (Kfl K).obj Q.t)
    (x := ((Kfl K).obj Q.t).elementsMk (op Q.s) Q.x)
    (y := ((Kfl K).obj Q.t).elementsMk (op P.s) (act1 K f.b P.x))
    f.a.op f.w.symm)

/-- **`Z(K) ⥤ ∫_T H`**. -/
def ZG : ZObj K ⥤ Grothendieck (Hfun K) where
  obj := zgObj
  map f := ⟨f.b, zgFiber f⟩
  map_id P := groth_ext _ _ rfl (by
    rw [fv_id]
    exact op_id (X := P.s))
  map_comp f g := groth_ext _ _ rfl (by rw [fv_comp]; rfl)

lemma fv_ZG {P Q : ZObj K} (f : P ⟶ Q) : fv (ZG.map f) = (f : ZHom P Q).a.op := rfl

instance : (ZG (K := K)).Faithful where
  map_injective {_ _} f g h := by
    refine ZHom.ext' ?_ (congrArg Grothendieck.Hom.base h)
    have := congrArg fv h
    exact Quiver.Hom.op_inj this

instance : (ZG (K := K)).Full where
  map_surjective {P Q} f :=
    ⟨⟨(fv f).unop, f.base, (f.fiber.unop.2).symm⟩, groth_ext _ _ rfl rfl⟩

instance : (ZG (K := K)).EssSurj where
  mem_essImage X := ⟨⟨X.fiber.unop.1.unop, X.base, X.fiber.unop.2⟩, ⟨Iso.refl _⟩⟩

instance : (ZG (K := K)).IsEquivalence where

/-! ### The product element category is the Grothendieck construction of `E` -/

/-- The underlying arrow `s ⟶ s'` (in `Sᵒᵖ`) of the fiber of an arrow of `∫_T E`. -/
abbrev ev' {X Y : Grothendieck (Ecov K)} (f : X ⟶ Y) : X.fiber.1 ⟶ Y.fiber.1 := f.fiber.1

lemma groth_ext' {X Y : Grothendieck (Ecov K)} (f g : X ⟶ Y) (hb : f.base = g.base)
    (hv : ev' f = ev' g) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  simp only at hb
  subst hb
  congr
  exact Functor.Elements.hom_ext hv

lemma ev'_id (X : Grothendieck (Ecov K)) : ev' (𝟙 X) = 𝟙 _ := by
  change ((eqToHom (by simp) :
    ((Ecov K).map (𝟙 X.base)).toFunctor.obj X.fiber ⟶ X.fiber)).1 = _
  erw [eqToHom_val]
  exact eqToHom_refl _ _

lemma ev'_comp {X Y Z : Grothendieck (Ecov K)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ev' (f ≫ g) = ev' f ≫ ev' g := by
  change ((eqToHom _ ≫ ((Ecov K).map g.base).toFunctor.map f.fiber ≫ g.fiber)).1 = _
  erw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, eqToHom_val]
  erw [eqToHom_refl, Category.id_comp]
  rfl

lemma pair_split {X Y : Sᵒᵖ × T} (f : X ⟶ Y) (x : K.obj X) :
    K.map ((f.1, 𝟙 Y.2) : (X.1, Y.2) ⟶ Y) (K.map ((𝟙 X.1, f.2) : X ⟶ (X.1, Y.2)) x) =
      K.map f x := by
  rw [← Functor.map_comp_apply, show ((𝟙 X.1, f.2) : X ⟶ (X.1, Y.2)) ≫ ((f.1, 𝟙 Y.2) : (X.1, Y.2) ⟶ Y) = f from
    Prod.ext (Category.id_comp f.1) (Category.comp_id f.2)]

lemma elem_w {P Q : K.Elements} (f : P ⟶ Q) :
    ((Kfl K).obj Q.1.2).map f.1.1 (act1 K f.1.2 P.2) = Q.2 :=
  (pair_split f.1 P.2).trans f.2

variable (K) in
/-- **`∫_{Sᵒᵖ × T} K ⥤ ∫_T E`**. -/
def EG : K.Elements ⥤ Grothendieck (Ecov K) where
  obj P := ⟨P.1.2, ((Kfl K).obj P.1.2).elementsMk P.1.1 P.2⟩
  map {P Q} f := ⟨f.1.2, Functor.Elements.homMk (F := (Kfl K).obj Q.1.2)
    (x := ((Kfl K).obj Q.1.2).elementsMk P.1.1 (act1 K f.1.2 P.2))
    (y := ((Kfl K).obj Q.1.2).elementsMk Q.1.1 Q.2) f.1.1 (elem_w f)⟩
  map_id P := groth_ext' _ _ rfl (by rw [ev'_id]; rfl)
  map_comp f g := groth_ext' _ _ rfl (by rw [ev'_comp]; rfl)

instance : (EG K).Faithful where
  map_injective {_ _} f g h := by
    apply Functor.Elements.hom_ext
    exact Prod.ext (congrArg ev' h) (congrArg Grothendieck.Hom.base h)

instance : (EG K).Full where
  map_surjective {P Q} f := by
    refine ⟨⟨(ev' f, f.base), ?_⟩, groth_ext' _ _ rfl rfl⟩
    exact (pair_split (Y := Q.1) ((ev' f, f.base) : P.1 ⟶ Q.1) P.2).symm.trans f.fiber.2

instance : (EG K).EssSurj where
  mem_essImage X := ⟨K.elementsMk (X.fiber.1, X.base) X.fiber.2, ⟨Iso.refl _⟩⟩

instance : (EG K).IsEquivalence where

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ
