module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Permutative categories as object/arrow data

A permutative category in the sense of `topological-permutative-category` is given by an
object set `Ob`, an arrow set `Mor`, source/target/identity/composition, a strictly
associative and strictly unital tensor on objects and arrows, and a symmetry
`σ(a, b) : a ⊗ b → b ⊗ a` satisfying (compositions read left to right)
`σ(∗, a) = σ(a, ∗) = Id_a`, `σ(a,b) σ(b,a) = Id_{a⊗b}` and
`σ(a ⊗ b, c) = (Id_a ⊗ σ(b,c)) (σ(a,c) ⊗ Id_b)`.

We build the underlying Mathlib category, its strict monoidal structure, and its
`SymmetricCategory` structure; the second hexagon is derived from the given one and the
symmetry relation.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

/-- Object/arrow data of a small category, with composition read left to right. -/
structure ArrowCat where
  /-- objects -/
  Ob : Type u
  /-- arrows -/
  Mor : Type u
  src : Mor → Ob
  tgt : Mor → Ob
  ident : Ob → Mor
  comp : (f g : Mor) → tgt f = src g → Mor
  src_ident : ∀ a, src (ident a) = a
  tgt_ident : ∀ a, tgt (ident a) = a
  src_comp : ∀ f g h, src (comp f g h) = src f
  tgt_comp : ∀ f g h, tgt (comp f g h) = tgt g
  ident_comp : ∀ f, comp (ident (src f)) f (tgt_ident _) = f
  comp_ident : ∀ f, comp f (ident (tgt f)) (src_ident _).symm = f
  assoc : ∀ f g k (h₁ : tgt f = src g) (h₂ : tgt g = src k),
    comp (comp f g h₁) k ((tgt_comp f g h₁).trans h₂) =
      comp f (comp g k h₂) (h₁.trans (src_comp g k h₂).symm)

namespace ArrowCat

variable (A : ArrowCat.{u})

/-- The objects of the underlying category. -/
abbrev Obj : Type u := A.Ob

/-- Arrows `a ⟶ b` of the underlying category. -/
@[ext]
structure Hom (a b : A.Ob) where
  /-- the underlying arrow -/
  val : A.Mor
  src_eq : A.src val = a
  tgt_eq : A.tgt val = b

instance category : Category A.Obj where
  Hom a b := Hom A a b
  id a := ⟨A.ident a, A.src_ident a, A.tgt_ident a⟩
  comp f g := ⟨A.comp f.val g.val (f.tgt_eq.trans g.src_eq.symm),
    (A.src_comp _ _ _).trans f.src_eq, (A.tgt_comp _ _ _).trans g.tgt_eq⟩
  id_comp f := by
    apply Hom.ext
    obtain ⟨f, rfl, rfl⟩ := f
    exact A.ident_comp f
  comp_id f := by
    apply Hom.ext
    obtain ⟨f, rfl, rfl⟩ := f
    exact A.comp_ident f
  assoc f g k := by
    apply Hom.ext
    exact A.assoc _ _ _ _ _

variable {A}

@[ext] lemma hom_ext {a b : A.Obj} {f g : a ⟶ b} (h : (f : Hom A a b).val = (g : Hom A a b).val) :
    f = g := Hom.ext h

@[simp] lemma id_val (a : A.Obj) : (𝟙 a : Hom A a a).val = A.ident a := rfl

@[simp] lemma comp_val {a b c : A.Obj} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : Hom A a c).val = A.comp (f : Hom A a b).val (g : Hom A b c).val
      ((f : Hom A a b).tgt_eq.trans (g : Hom A b c).src_eq.symm) := rfl

@[simp] lemma eqToHom_val {a b : A.Obj} (h : a = b) :
    (eqToHom h : Hom A a b).val = A.ident a := by subst h; rfl

lemma eqToHom_comp_comp_eqToHom_val {a a' b b' : A.Obj} (h₁ : a = a') (f : a' ⟶ b')
    (h₂ : b' = b) : ((eqToHom h₁ ≫ f ≫ eqToHom h₂ : a ⟶ b) : Hom A a b).val = (f : Hom A a' b').val := by
  subst h₁ h₂; simp

end ArrowCat

/-- A permutative category in object/arrow form. -/
structure PermCat extends ArrowCat.{u} where
  unit : Ob
  tensorOb : Ob → Ob → Ob
  tensorMor : Mor → Mor → Mor
  src_tensor : ∀ f g, src (tensorMor f g) = tensorOb (src f) (src g)
  tgt_tensor : ∀ f g, tgt (tensorMor f g) = tensorOb (tgt f) (tgt g)
  tensor_ident : ∀ a b, tensorMor (ident a) (ident b) = ident (tensorOb a b)
  tensor_comp : ∀ f f' g g' (h : tgt f = src f') (h' : tgt g = src g'),
    tensorMor (comp f f' h) (comp g g' h') =
      comp (tensorMor f g) (tensorMor f' g') (by rw [tgt_tensor, src_tensor, h, h'])
  tensorOb_assoc : ∀ a b c, tensorOb (tensorOb a b) c = tensorOb a (tensorOb b c)
  tensorMor_assoc : ∀ f g k, tensorMor (tensorMor f g) k = tensorMor f (tensorMor g k)
  unit_tensorOb : ∀ a, tensorOb unit a = a
  tensorOb_unit : ∀ a, tensorOb a unit = a
  unit_tensorMor : ∀ f, tensorMor (ident unit) f = f
  tensorMor_unit : ∀ f, tensorMor f (ident unit) = f
  sym : Ob → Ob → Mor
  src_sym : ∀ a b, src (sym a b) = tensorOb a b
  tgt_sym : ∀ a b, tgt (sym a b) = tensorOb b a
  sym_natural : ∀ f g,
    comp (tensorMor f g) (sym (tgt f) (tgt g)) (by rw [tgt_tensor, src_sym]) =
      comp (sym (src f) (src g)) (tensorMor g f) (by rw [tgt_sym, src_tensor])
  sym_unit_left : ∀ a, sym unit a = ident a
  sym_unit_right : ∀ a, sym a unit = ident a
  sym_sym : ∀ a b, comp (sym a b) (sym b a) (by rw [tgt_sym, src_sym]) = ident (tensorOb a b)
  hexagon : ∀ a b c, sym (tensorOb a b) c =
    comp (tensorMor (ident a) (sym b c)) (tensorMor (sym a c) (ident b))
      (by rw [tgt_tensor, src_tensor, tgt_ident, tgt_sym, src_sym, src_ident, tensorOb_assoc])

namespace ArrowCat

variable (A : ArrowCat.{u})

lemma comp_ident' (f : A.Mor) (a : A.Ob) (h : A.tgt f = A.src (A.ident a)) :
    A.comp f (A.ident a) h = f := by
  have ha : A.tgt f = a := h.trans (A.src_ident a)
  subst ha; exact A.comp_ident f

lemma ident_comp' (a : A.Ob) (f : A.Mor) (h : A.tgt (A.ident a) = A.src f) :
    A.comp (A.ident a) f h = f := by
  have ha : a = A.src f := (A.tgt_ident a).symm.trans h
  subst ha; exact A.ident_comp f

lemma assoc' (f g k : A.Mor) (h₁ : A.tgt f = A.src g) (h₂ : A.tgt g = A.src k)
    (h₃ : A.tgt (A.comp f g h₁) = A.src k) (h₄ : A.tgt f = A.src (A.comp g k h₂)) :
    A.comp (A.comp f g h₁) k h₃ = A.comp f (A.comp g k h₂) h₄ :=
  A.assoc f g k h₁ h₂

/-- The identity arrow regarded as an isomorphism between equal objects; its underlying
arrows are definitionally identities. -/
def identIso {a b : A.Obj} (h : a = b) : a ≅ b where
  hom := ⟨A.ident a, A.src_ident a, (A.tgt_ident a).trans h⟩
  inv := ⟨A.ident b, A.src_ident b, (A.tgt_ident b).trans h.symm⟩
  hom_inv_id := by subst h; exact hom_ext (A.comp_ident' _ _ _)
  inv_hom_id := by subst h; exact hom_ext (A.comp_ident' _ _ _)

lemma comp_congr {f f' g g' : A.Mor} (hf : f = f') (hg : g = g') (h : A.tgt f = A.src g) :
    A.comp f g h = A.comp f' g' (hf ▸ hg ▸ h) := by subst hf hg; rfl

end ArrowCat

namespace PermCat

variable (P : PermCat.{u})

/-- The underlying category of a permutative category. -/
abbrev Obj : Type u := P.toArrowCat.Obj

/-- The strict monoidal structure data. -/
instance monoidalStruct : MonoidalCategoryStruct P.Obj where
  tensorObj a b := P.tensorOb a b
  tensorHom f g := ⟨P.tensorMor f.val g.val, by rw [P.src_tensor, f.src_eq, g.src_eq],
    by rw [P.tgt_tensor, f.tgt_eq, g.tgt_eq]⟩
  whiskerLeft a _ _ g := ⟨P.tensorMor (P.ident a) g.val,
    by rw [P.src_tensor, P.src_ident, g.src_eq], by rw [P.tgt_tensor, P.tgt_ident, g.tgt_eq]⟩
  whiskerRight f b := ⟨P.tensorMor f.val (P.ident b),
    by rw [P.src_tensor, P.src_ident, f.src_eq], by rw [P.tgt_tensor, P.tgt_ident, f.tgt_eq]⟩
  tensorUnit := P.unit
  associator a b c := ArrowCat.identIso _ (P.tensorOb_assoc a b c)
  leftUnitor a := ArrowCat.identIso _ (P.unit_tensorOb a)
  rightUnitor a := ArrowCat.identIso _ (P.tensorOb_unit a)

variable {P}

@[simp] lemma tensorHom_val {a b c d : P.Obj} (f : a ⟶ b) (g : c ⟶ d) :
    ((f ⊗ₘ g : (P.tensorOb a c : P.Obj) ⟶ P.tensorOb b d) : ArrowCat.Hom _ _ _).val =
      P.tensorMor (f : ArrowCat.Hom _ a b).val (g : ArrowCat.Hom _ c d).val := rfl

@[simp] lemma whiskerLeft_val (a : P.Obj) {b c : P.Obj} (g : b ⟶ c) :
    ((a ◁ g : (P.tensorOb a b : P.Obj) ⟶ P.tensorOb a c) : ArrowCat.Hom _ _ _).val =
      P.tensorMor (P.ident a) (g : ArrowCat.Hom _ b c).val := rfl

@[simp] lemma whiskerRight_val {a b : P.Obj} (f : a ⟶ b) (c : P.Obj) :
    ((f ▷ c : (P.tensorOb a c : P.Obj) ⟶ P.tensorOb b c) : ArrowCat.Hom _ _ _).val =
      P.tensorMor (f : ArrowCat.Hom _ a b).val (P.ident c) := rfl

@[simp] lemma tensorUnit_eq : (𝟙_ P.Obj) = P.unit := rfl

@[simp] lemma tensorObj_eq (a b : P.Obj) : a ⊗ b = P.tensorOb a b := rfl

lemma associator_hom_val (a b c : P.Obj) :
    (((MonoidalCategoryStruct.associator a b c).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident (P.tensorOb (P.tensorOb a b) c) :=
  rfl

lemma leftUnitor_hom_val (a : P.Obj) :
    (((MonoidalCategoryStruct.leftUnitor a).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident (P.tensorOb P.unit a) :=
  rfl

lemma rightUnitor_hom_val (a : P.Obj) :
    (((MonoidalCategoryStruct.rightUnitor a).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident (P.tensorOb a P.unit) :=
  rfl

attribute [local simp] associator_hom_val leftUnitor_hom_val rightUnitor_hom_val
  ArrowCat.comp_ident' ArrowCat.ident_comp'

instance monoidal : MonoidalCategory P.Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun a b => ArrowCat.hom_ext (P.tensor_ident a b))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => ArrowCat.hom_ext (by
      simp only [ArrowCat.comp_val, tensorHom_val]
      rw [P.tensor_comp]))
    (associator_naturality := fun f₁ f₂ f₃ => ArrowCat.hom_ext (by
      simp [P.tensorMor_assoc]))
    (leftUnitor_naturality := fun f => ArrowCat.hom_ext (by
      simp [P.unit_tensorMor]))
    (rightUnitor_naturality := fun f => ArrowCat.hom_ext (by
      simp [P.tensorMor_unit]))
    (pentagon := fun a b c d => ArrowCat.hom_ext (by
      simp [P.tensor_ident]))
    (triangle := fun a b => ArrowCat.hom_ext (by
      simp [P.tensor_ident]))

lemma associator_inv_val (a b c : P.Obj) :
    (((MonoidalCategoryStruct.associator a b c).inv : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident (P.tensorOb a (P.tensorOb b c)) :=
  rfl

attribute [local simp] associator_inv_val

/-- Naturality of the symmetry with explicit endpoints. -/
lemma sym_natural' (f g : P.Mor) {a b c d : P.Ob} (hf : P.src f = a) (hf' : P.tgt f = b)
    (hg : P.src g = c) (hg' : P.tgt g = d) (h₁ : P.tgt (P.tensorMor f g) = P.src (P.sym b d))
    (h₂ : P.tgt (P.sym a c) = P.src (P.tensorMor g f)) :
    P.comp (P.tensorMor f g) (P.sym b d) h₁ = P.comp (P.sym a c) (P.tensorMor g f) h₂ := by
  subst hf hf' hg hg'; exact P.sym_natural f g

/-- The symmetry as an isomorphism of the underlying category. -/
def braidingIso (a b : P.Obj) : P.tensorOb a b ≅ (P.tensorOb b a : P.Obj) where
  hom := ⟨P.sym a b, P.src_sym a b, P.tgt_sym a b⟩
  inv := ⟨P.sym b a, P.src_sym b a, P.tgt_sym b a⟩
  hom_inv_id := ArrowCat.hom_ext (P.sym_sym a b)
  inv_hom_id := ArrowCat.hom_ext (P.sym_sym b a)

@[simp] lemma braidingIso_hom_val (a b : P.Obj) :
    ((braidingIso a b).hom : ArrowCat.Hom _ _ _).val = P.sym a b := rfl

lemma braidingIso_inv (a b : P.Obj) : (braidingIso a b).inv = (braidingIso b a).hom := rfl

lemma braiding_naturality_left' {a b : P.Obj} (f : a ⟶ b) (c : P.Obj) :
    f ▷ c ≫ (braidingIso b c).hom = (braidingIso a c).hom ≫ c ◁ f := ArrowCat.hom_ext (by
  obtain ⟨f, hf, hf'⟩ := f
  exact sym_natural' f (P.ident c) hf hf' (P.src_ident c) (P.tgt_ident c) _ _)

lemma braiding_naturality_right' (a : P.Obj) {b c : P.Obj} (g : b ⟶ c) :
    a ◁ g ≫ (braidingIso a c).hom = (braidingIso a b).hom ≫ g ▷ a := ArrowCat.hom_ext (by
  obtain ⟨g, hg, hg'⟩ := g
  exact sym_natural' (P.ident a) g (P.src_ident a) (P.tgt_ident a) hg hg' _ _)

lemma hexagon_reverse' (a b c : P.Obj) :
    (α_ a b c).inv ≫ (braidingIso (a ⊗ b) c).hom ≫ (α_ c a b).inv =
      a ◁ (braidingIso b c).hom ≫ (α_ a c b).inv ≫ (braidingIso a c).hom ▷ b :=
  ArrowCat.hom_ext (by
    simp only [ArrowCat.comp_val, whiskerLeft_val, whiskerRight_val, braidingIso_hom_val,
      associator_inv_val, ArrowCat.ident_comp', ArrowCat.comp_ident', tensorObj_eq]
    exact P.hexagon a b c)

instance symmetric : SymmetricCategory P.Obj where
  braiding a b := braidingIso a b
  braiding_naturality_left f c := braiding_naturality_left' f c
  braiding_naturality_right a _ _ g := braiding_naturality_right' a g
  hexagon_reverse a b c := hexagon_reverse' a b c
  hexagon_forward a b c := by
    have h2 : ((α_ b c a).symm ≪≫ braidingIso (b ⊗ c) a ≪≫ (α_ a b c).symm) =
        (whiskerLeftIso b (braidingIso c a) ≪≫ (α_ b a c).symm ≪≫
          whiskerRightIso (braidingIso b a) c) :=
      Iso.ext (by simpa using hexagon_reverse' b c a)
    have h3 := congrArg (fun e => e.symm.hom) h2
    simpa [braidingIso_inv] using h3
  symmetry a b := (braidingIso a b).hom_inv_id

@[simp] lemma braiding_hom_val (a b : P.Obj) :
    (((β_ a b).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.sym a b := rfl

end PermCat


end StableAdams.SectionedFibrationClassification
