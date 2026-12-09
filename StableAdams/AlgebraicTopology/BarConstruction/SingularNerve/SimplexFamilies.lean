module

public import Mathlib.Analysis.Convex.StdSimplex
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.InternalNerve
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Families of an internal category over standard simplices

For a continuous internal category `A` and `Δ = [k]`, **`Fam A Δ`** is the (ordinary, discrete) category whose
objects are continuous families `Δ^k → Ob A` and whose arrows are continuous families of arrows `Δ^k → Mor A` with
matching sources and targets, composed pointwise.

* **`dlm θ`**: the affine simplex map of a simplicial operator `θ` (`dlm_id`, `dlm_comp`);
* **`toStr`**: a continuous family of strings `Δ^k → N_n A` gives a string of `n` composable
  families over `Δ^k`; **`ofStrFun`** evaluates a string of families at a point of `Δ^k`, and the
  result depends continuously on the point (`continuous_ofStrFun`).
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-- The standard topological simplex of `Δ`. -/
abbrev Tk (Δ : SimplexCategoryᵒᵖ) : Type := stdSimplex ℝ (Fin (Δ.unop.len + 1))

/-- The affine simplex map of a simplicial operator. -/
def dlm {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') : C(Tk Δ', Tk Δ) :=
  ⟨stdSimplex.map θ.unop.toOrderHom, stdSimplex.continuous_map _⟩

theorem dlm_id (Δ : SimplexCategoryᵒᵖ) : dlm (𝟙 Δ) = ContinuousMap.id _ :=
  ContinuousMap.ext fun t => stdSimplex.map_id_apply t

theorem dlm_comp {Δ Δ' Δ'' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (θ' : Δ' ⟶ Δ'') :
    dlm (θ ≫ θ') = (dlm θ).comp (dlm θ') :=
  ContinuousMap.ext fun t => by
    change stdSimplex.map (θ'.unop ≫ θ.unop).toOrderHom t =
      stdSimplex.map θ.unop.toOrderHom (stdSimplex.map θ'.unop.toOrderHom t)
    rw [stdSimplex.map_comp_apply]
    rfl

variable (A : ContArrowCat.{0})

/-- **A family of objects over a standard simplex.** -/
@[ext]
structure Fam (Δ : SimplexCategoryᵒᵖ) where
  x : C(Tk Δ, A.Ob)

variable {A}

/-- Families of arrows with prescribed sources and targets. -/
def FHom {Δ : SimplexCategoryᵒᵖ} (a b : Fam A Δ) : Type :=
  {f : C(Tk Δ, A.Mor) // ∀ t, A.src (f t) = a.x t ∧ A.tgt (f t) = b.x t}

theorem ident_comp' (a : A.Ob) (f : A.Mor) (ha : A.src f = a) (h : A.tgt (A.ident a) = A.src f) :
    A.comp (A.ident a) f h = f := by
  subst ha; exact A.ident_comp f

theorem comp_ident' (b : A.Ob) (f : A.Mor) (hb : A.tgt f = b) (h : A.tgt f = A.src (A.ident b)) :
    A.comp f (A.ident b) h = f := by
  subst hb; exact A.comp_ident f

/-- The identity family. -/
def fId {Δ : SimplexCategoryᵒᵖ} (a : Fam A Δ) : FHom a a :=
  ⟨⟨fun t => A.ident (a.x t), A.continuous_ident.comp a.x.continuous⟩,
    fun t => ⟨A.src_ident _, A.tgt_ident _⟩⟩

/-- Pointwise composition. -/
def fComp {Δ : SimplexCategoryᵒᵖ} {a b c : Fam A Δ} (f : FHom a b) (g : FHom b c) : FHom a c :=
  ⟨⟨fun t => A.comp (f.1 t) (g.1 t) ((f.2 t).2.trans (g.2 t).1.symm),
      ContArrowCat.continuous_comp_fam f.1.continuous g.1.continuous _⟩,
    fun t => ⟨(A.src_comp _ _ _).trans (f.2 t).1, (A.tgt_comp _ _ _).trans (g.2 t).2⟩⟩

instance famCategory (Δ : SimplexCategoryᵒᵖ) : Category (Fam A Δ) where
  Hom := FHom
  id := fId
  comp := fComp
  id_comp f := Subtype.ext (ContinuousMap.ext fun t => ident_comp' _ _ (f.2 t).1 _)
  comp_id f := Subtype.ext (ContinuousMap.ext fun t => comp_ident' _ _ (f.2 t).2 _)
  assoc f g h := Subtype.ext (ContinuousMap.ext fun t => A.assoc _ _ _ _ _)

theorem fHom_ext {Δ : SimplexCategoryᵒᵖ} {a b : Fam A Δ} {f g : a ⟶ b} (h : ∀ t, f.1 t = g.1 t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] theorem id_val {Δ : SimplexCategoryᵒᵖ} (a : Fam A Δ) (t : Tk Δ) :
    (𝟙 a : a ⟶ a).1 t = A.ident (a.x t) := rfl

@[simp] theorem comp_val {Δ : SimplexCategoryᵒᵖ} {a b c : Fam A Δ} (f : a ⟶ b) (g : b ⟶ c) (t : Tk Δ) :
    (f ≫ g).1 t = A.comp (f.1 t) (g.1 t) ((f.2 t).2.trans (g.2 t).1.symm) := rfl

/-! ### The singular nerve as the diagonal -/

section Strings

variable {Δ : SimplexCategoryᵒᵖ}

theorem continuous_arrHom {n : ℕ} {i j : Fin (n + 1)} (h : i ⟶ j) :
    Continuous fun F : A.Level n => ((F.map h : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have e : ∀ F : A.Level n, ContArrowCat.arr F i j (leOfHom h) = ((F.map h : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
    fun F => by unfold ContArrowCat.arr; rw [Subsingleton.elim (homOfLE (leOfHom h)) h]
  exact (ContArrowCat.continuous_arr (A := A) ((j : ℕ) - i) i j (leOfHom h)
    (by have := leOfHom h; omega)).congr e

/-- **A family of strings gives a string of families.** -/
def toStr {n : ℕ} (σ : C(Tk Δ, A.Level n)) : ComposableArrows (Fam A Δ) n where
  obj i := ⟨⟨fun t => ((σ t : ComposableArrows A.Obj n).obj i : A.Ob),
      (ContArrowCat.continuous_obj i).comp σ.continuous⟩⟩
  map {i j} h := ⟨⟨fun t => (((σ t).map h : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
      (continuous_arrHom h).comp σ.continuous⟩, fun t => ⟨((σ t).map h).src_eq, ((σ t).map h).tgt_eq⟩⟩
  map_id i := fHom_ext fun t => by
    change (((σ t).map (𝟙 i) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
    rw [(σ t).map_id]; rfl
  map_comp f g := fHom_ext fun t => by
    change (((σ t).map (f ≫ g) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
    rw [(σ t).map_comp]; rfl

/-- A string of families evaluated at a point. -/
def ofStrFun {n : ℕ} (c : ComposableArrows (Fam A Δ) n) (t : Tk Δ) : A.Level n where
  obj i := ((c.obj i).x t : A.Obj)
  map {i j} h := ⟨(c.map h).1 t, ((c.map h).2 t).1, ((c.map h).2 t).2⟩
  map_id i := ArrowCat.Hom.ext (by rw [c.map_id]; rfl)
  map_comp f g := ArrowCat.Hom.ext (by rw [c.map_comp]; rfl)

theorem continuous_ofStrFun {n : ℕ} (c : ComposableArrows (Fam A Δ) n) : Continuous (ofStrFun c) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => (c.obj i).x.continuous).prodMk (continuous_pi fun i => ?_)
  exact (c.map _).1.continuous

end Strings

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
