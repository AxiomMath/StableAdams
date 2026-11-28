module

public import StableAdams.CategoryTheory.Pro.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Colimits of a contravariant module-valued functor along a pro-object

Let `Φ : C ⥤ (ModuleCat k)ᵒᵖ` and let `X` be a pro-object of `C` (`StableAdams.EtaleHomotopyType.Pro.Obj`).
`Cl Φ X` is the colimit `colim_{i ∈ X.Iᵒᵖ} Φ(X i)`, as a quotient of `Σ i, Φ(X i)` by restriction.

* `clMap Φ φ : Cl Φ Y → Cl Φ X` for a pro-morphism `φ : X ⟶ Y`, with `clMap_id`, `clMap_comp`;
* `bijective_clMap_of_isIso`: isomorphisms of pro-objects induce bijections;
* `cl_eq_iff`: for a cofiltered index, two classes agree iff they agree after restriction to a
  common refinement.
-/

noncomputable section

universe u v w₁ w₂

open CategoryTheory Opposite

namespace StableAdams.EtaleHomotopyType

namespace ProCl

open Pro

variable {k : Type u} [Ring k] {C : Type v} [Category C] (Φ : C ⥤ (ModuleCat.{u} k)ᵒᵖ)

/-- Pullback along `g` through `Φ`. -/
abbrev pb {c d : C} (g : c ⟶ d) : (Φ.obj d).unop →ₗ[k] (Φ.obj c).unop := (Φ.map g).unop.hom

lemma pb_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : (Φ.obj c).unop) :
    pb Φ (f ≫ g) x = pb Φ f (pb Φ g x) := by
  rw [pb, Φ.map_comp]
  rfl

lemma pb_id (c : C) (x : (Φ.obj c).unop) : pb Φ (𝟙 c) x = x := by
  rw [pb, Φ.map_id]
  rfl

/-- The restriction relation. -/
inductive Rel (X : Obj.{w₁, w₂} C) :
    (Σ i : X.I, (Φ.obj (X.F.obj i)).unop) → (Σ i : X.I, (Φ.obj (X.F.obj i)).unop) → Prop
  | restrict {l i : X.I} (a : l ⟶ i) (c : (Φ.obj (X.F.obj i)).unop) :
      Rel X ⟨i, c⟩ ⟨l, pb Φ (X.F.map a) c⟩

/-- **The colimit** `colim_i Φ(X i)`. -/
def Cl (X : Obj.{w₁, w₂} C) : Type (max w₁ u) := Quot (Rel Φ X)

variable {Φ}

/-- The class of an element at index `i`. -/
def cl {X : Obj.{w₁, w₂} C} (i : X.I) (c : (Φ.obj (X.F.obj i)).unop) : Cl Φ X := Quot.mk _ ⟨i, c⟩

lemma cl_restrict {X : Obj.{w₁, w₂} C} {l i : X.I} (a : l ⟶ i) (c : (Φ.obj (X.F.obj i)).unop) :
    cl i c = cl l (pb Φ (X.F.map a) c) :=
  Quot.sound (Rel.restrict a c)

/-- Functions on the colimit from functions on representatives invariant under restriction. -/
def Cl.lift {X : Obj.{w₁, w₂} C} {T : Sort*} (t : ∀ i, (Φ.obj (X.F.obj i)).unop → T)
    (ht : ∀ {l i : X.I} (a : l ⟶ i) (c : (Φ.obj (X.F.obj i)).unop),
      t i c = t l (pb Φ (X.F.map a) c)) : Cl Φ X → T :=
  Quot.lift (fun p => t p.1 p.2) (by rintro _ _ ⟨a, c⟩; exact ht a c)

@[simp] lemma Cl.lift_cl {X : Obj.{w₁, w₂} C} {T : Sort*} (t : ∀ i, (Φ.obj (X.F.obj i)).unop → T)
    (ht) (i : X.I) (c : (Φ.obj (X.F.obj i)).unop) : Cl.lift t ht (cl i c) = t i c := rfl

lemma cl_surjective {X : Obj.{w₁, w₂} C} (x : Cl Φ X) : ∃ i c, x = cl i c := by
  induction x using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

variable (Φ) in
/-- The value at a germ. -/
def germVal {X : Obj.{w₁, w₂} C} {d : C} (c : (Φ.obj d).unop) : Germ X d → Cl Φ X :=
  Germ.lift (fun i f => cl i (pb Φ f c)) (by
    intro l i a f
    rw [cl_restrict a, pb_comp])

@[simp] lemma germVal_mk {X : Obj.{w₁, w₂} C} {d : C} (c : (Φ.obj d).unop) (i : X.I)
    (f : X.F.obj i ⟶ d) : germVal Φ c (Germ.mk i f) = cl i (pb Φ f c) := rfl

lemma germVal_post {X : Obj.{w₁, w₂} C} {d d' : C} (h : d ⟶ d') (c : (Φ.obj d').unop)
    (g : Germ X d) : germVal Φ c (Germ.post h g) = germVal Φ (pb Φ h c) g := by
  obtain ⟨i, f, rfl⟩ := Germ.mk_surjective g
  rw [Germ.post_mk, germVal_mk, germVal_mk, pb_comp]

variable (Φ) in
/-- **The map of colimits induced by a pro-morphism** `φ : X ⟶ Y`. -/
def clMap {X Y : Obj.{w₁, w₂} C} (φ : X ⟶ Y) : Cl Φ Y → Cl Φ X :=
  Quot.lift (fun p => germVal Φ p.2 (Hom.app φ p.1)) (by
    rintro _ _ ⟨b, c⟩
    change germVal Φ c (Hom.app φ _) = germVal Φ (pb Φ (Y.F.map b) c) (Hom.app φ _)
    rw [← germVal_post, Hom.compat])

@[simp] lemma clMap_cl {X Y : Obj.{w₁, w₂} C} (φ : X ⟶ Y) (j : Y.I) (c : (Φ.obj (Y.F.obj j)).unop) :
    clMap Φ φ (cl j c) = germVal Φ c (Hom.app φ j) := rfl

lemma clMap_cl_of_app {X Y : Obj.{w₁, w₂} C} (φ : X ⟶ Y) {j : Y.I} {i : X.I}
    {f : X.F.obj i ⟶ Y.F.obj j} (h : Hom.app φ j = Germ.mk i f) (c : (Φ.obj (Y.F.obj j)).unop) :
    clMap Φ φ (cl j c) = cl i (pb Φ f c) := by
  rw [clMap_cl, h, germVal_mk]

lemma clMap_id (X : Obj.{w₁, w₂} C) (x : Cl Φ X) : clMap Φ (𝟙 X) x = x := by
  obtain ⟨i, c, rfl⟩ := cl_surjective x
  rw [clMap_cl_of_app (𝟙 X) (hom_app_id X i), pb_id]

lemma germVal_pre {X Y : Obj.{w₁, w₂} C} (φ : X ⟶ Y) {d : C} (c : (Φ.obj d).unop) (g : Germ Y d) :
    germVal Φ c (Hom.pre φ g) = clMap Φ φ (germVal Φ c g) := by
  obtain ⟨j, f, rfl⟩ := Germ.mk_surjective g
  rw [Hom.pre_mk, germVal_post, germVal_mk, clMap_cl]

lemma clMap_comp {X Y Z : Obj.{w₁, w₂} C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : Cl Φ Z) :
    clMap Φ (φ ≫ ψ) x = clMap Φ φ (clMap Φ ψ x) := by
  obtain ⟨l, c, rfl⟩ := cl_surjective x
  rw [clMap_cl, hom_app_comp, germVal_pre, clMap_cl]

/-- **Isomorphisms of pro-objects induce bijections of colimits.** -/
theorem bijective_clMap_of_isIso {X Y : Obj.{w₁, w₂} C} (φ : X ⟶ Y) [IsIso φ] :
    Function.Bijective (clMap Φ φ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨clMap Φ (inv φ), fun x => ?_, fun x => ?_⟩
  · rw [← clMap_comp, IsIso.inv_hom_id, clMap_id]
  · rw [← clMap_comp, IsIso.hom_inv_id, clMap_id]

/-- **Equality in the colimit over a cofiltered index.** -/
theorem cl_eq_iff {X : Obj.{w₁, w₂} C} [IsCofiltered X.I] {i i' : X.I}
    (c : (Φ.obj (X.F.obj i)).unop) (c' : (Φ.obj (X.F.obj i')).unop) :
    cl i c = cl i' c' ↔
      ∃ (l : X.I) (a : l ⟶ i) (b : l ⟶ i'), pb Φ (X.F.map a) c = pb Φ (X.F.map b) c' := by
  constructor
  · intro h
    have hE := Quot.eqvGen_exact h
    let R : (Σ i : X.I, (Φ.obj (X.F.obj i)).unop) → (Σ i : X.I, (Φ.obj (X.F.obj i)).unop) → Prop :=
      fun p q => ∃ (l : X.I) (a : l ⟶ p.1) (b : l ⟶ q.1),
        pb Φ (X.F.map a) p.2 = pb Φ (X.F.map b) q.2
    suffices hR : ∀ p q, Relation.EqvGen (Rel Φ X) p q → R p q from hR _ _ hE
    intro p q hpq
    induction hpq with
    | rel p q hr =>
      obtain ⟨a, c⟩ := hr
      exact ⟨_, a, 𝟙 _, by rw [X.F.map_id, pb_id]⟩
    | refl p => exact ⟨p.1, 𝟙 _, 𝟙 _, rfl⟩
    | symm p q _ ih =>
      obtain ⟨l, a, b, hab⟩ := ih
      exact ⟨l, b, a, hab.symm⟩
    | trans p q r _ _ ih₁ ih₂ =>
      obtain ⟨l₁, a₁, b₁, h₁⟩ := ih₁
      obtain ⟨l₂, a₂, b₂, h₂⟩ := ih₂
      let m := IsCofiltered.min l₁ l₂
      let u₁ := IsCofiltered.minToLeft l₁ l₂
      let u₂ := IsCofiltered.minToRight l₁ l₂
      let e := IsCofiltered.eqHom (u₁ ≫ b₁) (u₂ ≫ a₂)
      have he : e ≫ u₁ ≫ b₁ = e ≫ u₂ ≫ a₂ := by
        exact IsCofiltered.eq_condition (u₁ ≫ b₁) (u₂ ≫ a₂)
      have key : ∀ {l l' i : X.I} (f : l ⟶ l') (g : l' ⟶ i) (x : (Φ.obj (X.F.obj i)).unop),
          pb Φ (X.F.map (f ≫ g)) x = pb Φ (X.F.map f) (pb Φ (X.F.map g) x) := by
        intro l l' i f g x
        rw [X.F.map_comp, pb_comp]
      refine ⟨IsCofiltered.eq (u₁ ≫ b₁) (u₂ ≫ a₂), e ≫ u₁ ≫ a₁, e ≫ u₂ ≫ b₂, ?_⟩
      rw [← Category.assoc e u₁ a₁, key, h₁, ← key, Category.assoc, he, ← Category.assoc e u₂ a₂,
        key, h₂, ← key, Category.assoc]
  · rintro ⟨l, a, b, h⟩
    rw [cl_restrict a, cl_restrict b, h]

end ProCl

end StableAdams.EtaleHomotopyType
