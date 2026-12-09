module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Retractive simplicial sets over a base

* `Ret B`: retractive simplicial sets `B --s--> E --p--> B` with `s ≫ p = 𝟙 B`, with the category
  structure whose morphisms (`RetHom`) commute with both structure maps; `retB` is the trivial
  retractive object `B`;
* `Ch q`: the chains `c₀ ≤ ⋯ ≤ c_q` in a poset `J`, a finite type when `J` is finite (`finite_ch`);
* `cstBis X`: the constant bisimplicial set on `X`;
* `finitaryExtensive_sSet`: the category of simplicial sets is finitary extensive.
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RetBar

/-- **Retractive simplicial sets over `B`**: `B --s--> E --p--> B` with `s ≫ p = 1`. -/
structure Ret (B : SSet.{0}) where
  E : SSet.{0}
  s : B ⟶ E
  p : E ⟶ B
  sp : s ≫ p = 𝟙 B

variable {B : SSet.{0}}

/-- Maps of retractive simplicial sets: commuting with both arrows. -/
@[ext]
structure RetHom (X Y : Ret B) where
  f : X.E ⟶ Y.E
  hs : X.s ≫ f = Y.s := by aesop_cat
  hp : f ≫ Y.p = X.p := by aesop_cat

instance : Category (Ret B) where
  Hom := RetHom
  id X := ⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩
  comp g h := ⟨g.f ≫ h.f, by rw [← Category.assoc, g.hs, h.hs], by rw [Category.assoc, h.hp, g.hp]⟩

@[simp] theorem id_f (X : Ret B) : RetHom.f (𝟙 X) = 𝟙 X.E := rfl
@[simp] theorem comp_f {X Y Z : Ret B} (g : X ⟶ Y) (h : Y ⟶ Z) : RetHom.f (g ≫ h) = g.f ≫ h.f := rfl

theorem hom_ext {X Y : Ret B} {g h : X ⟶ Y} (e : g.f = h.f) : g = h := RetHom.ext e

/-! ### Chains in the index poset -/

section Bar

variable {J : Type} [PartialOrder J] (D : J ⥤ Ret B)

/-- Chains `c₀ ≤ ⋯ ≤ c_q` in `J`. -/
abbrev Ch (q : SimplexCategoryᵒᵖ) : Type := Fin (q.unop.len + 1) →o J

end Bar

/-! ### Constant bisimplicial sets -/

section Diag

variable (R : SimplexCategoryᵒᵖ ⥤ Ret B) {R' R'' : SimplexCategoryᵒᵖ ⥤ Ret B}

/-- The constant bisimplicial set on `X`. -/
abbrev cstBis (X : SSet.{0}) : SimplexCategoryᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj X

variable {R}

end Diag

/-! ### The trivial retractive object -/

/-- The trivial retractive object `B`. -/
def retB : Ret B := ⟨B, 𝟙 B, 𝟙 B, Category.id_comp _⟩

/-! ### Finitary extensivity and finiteness of chains -/

section BaseChange

instance finitaryExtensive_sSet : FinitaryExtensive SSet.{0} :=
  inferInstanceAs (FinitaryExtensive (SimplexCategoryᵒᵖ ⥤ Type))

variable {B' : SSet.{0}} {b : B ⟶ B'} {ι : Type} {F : ι → Ret B} {F' : ι → Ret B'}

instance finite_ch {J : Type} [PartialOrder J] [Finite J] (q : SimplexCategoryᵒᵖ) : Finite (Ch (J := J) q) :=
  Finite.of_injective (fun σ : Ch (J := J) q => (σ : Fin (q.unop.len + 1) → J)) DFunLike.coe_injective

variable {J : Type} [PartialOrder J] {D : J ⥤ Ret B} {D' : J ⥤ Ret B'}

end BaseChange

end StableAdams.ArithmeticFractureSquare.RetBar
