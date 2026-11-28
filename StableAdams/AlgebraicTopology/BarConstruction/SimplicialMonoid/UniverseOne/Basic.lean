module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.BisimplicialDiagonal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.McDuffSegalGroupCompletion.ActionBar

/-- A simplicial monoid acting degreewise and naturally on a simplicial set. -/
structure SAct where
  M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}
  X : SSet.{1}
  act : ∀ n, M.obj n → X.obj n → X.obj n
  one_act : ∀ n x, act n 1 x = x
  mul_act : ∀ n a b x, act n (a * b) x = act n a (act n b x)
  nat : ∀ {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (a : M.obj n) (x : X.obj n),
    X.map θ (act n a x) = act n' (M.map θ a) (X.map θ x)

variable (A : SAct)

/-- **The action category** in degree `n`. -/
abbrev ActCat (_n : SimplexCategoryᵒᵖ) : Type 1 := A.X.obj _n

instance (n : SimplexCategoryᵒᵖ) : SmallCategory (ActCat A n) where
  Hom x y := {a : A.M.obj n // A.act n a x = y}
  id x := ⟨1, A.one_act n x⟩
  comp f g := ⟨g.1 * f.1, by rw [A.mul_act, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm

lemma eqToHom_val {n : SimplexCategoryᵒᵖ} {x y : ActCat A n} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = 1 := by subst h; rfl

lemma comp_val {n : SimplexCategoryᵒᵖ} {x y z : ActCat A n} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = g.1 * f.1 := rfl

/-- The functor of action categories induced by a simplicial operator. -/
def actMap {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : ActCat A n ⥤ ActCat A n' where
  obj x := A.X.map θ x
  map {x y} f := ⟨A.M.map θ f.1, by rw [← A.nat, f.2]⟩
  map_id x := Subtype.ext (map_one (A.M.map θ).hom)
  map_comp f g := Subtype.ext (map_mul (A.M.map θ).hom _ _)

/-- **The action categories as a simplicial category.** -/
def actCatF : SimplexCategoryᵒᵖ ⥤ Cat.{1, 1} where
  obj n := Cat.of (ActCat A n)
  map θ := (actMap A θ).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change A.X.map (𝟙 n) x = x
      rw [A.X.map_id]; rfl
    · apply Subtype.ext
      rw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
      change A.M.map (𝟙 n) f.1 = f.1
      rw [A.M.map_id]; rfl
  map_comp θ θ' := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change A.X.map (θ ≫ θ') x = A.X.map θ' (A.X.map θ x)
      rw [A.X.map_comp]; rfl
    · apply Subtype.ext
      rw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
      change A.M.map (θ ≫ θ') f.1 = A.M.map θ' (A.M.map θ f.1)
      rw [A.M.map_comp]; rfl

/-- The bar, outer index the action degree `n`. -/
def barN : SimplexCategoryᵒᵖ ⥤ SSet.{1} := actCatF A ⋙ nerveFunctor

/-- **The two-sided bar** `(p, n) ↦ N_p(ActCat A n)`, outer index the bar degree. -/
def barB : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1} := (barN A).flip

/-- The diagonals of `barB` and `barN` agree. -/
def diagFlipIso : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB A) ≅ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barN A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    simp only [Iso.refl_hom]
    exact (((barN A).map θ).naturality θ).symm)

/-! ### Equivariant maps -/

/-- An equivariant map of simplicial monoid actions. -/
structure SActHom (A B : SAct) where
  φ : A.M ⟶ B.M
  g : A.X ⟶ B.X
  equiv : ∀ n a x, g.app n (A.act n a x) = B.act n (φ.app n a) (g.app n x)

variable {A} {B : SAct}

/-- The functor of action categories in degree `n`. -/
def actFun (h : SActHom A B) (n : SimplexCategoryᵒᵖ) : ActCat A n ⥤ ActCat B n where
  obj x := h.g.app n x
  map {x y} f := ⟨h.φ.app n f.1, by rw [← h.equiv, f.2]⟩
  map_id _ := Subtype.ext (map_one (h.φ.app n).hom)
  map_comp _ _ := Subtype.ext (map_mul (h.φ.app n).hom _ _)

/-- The map of action categories, natural in the degree. -/
def actNat (h : SActHom A B) : actCatF A ⟶ actCatF B where
  app n := (actFun h n).toCatHom
  naturality n n' θ := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · change h.g.app n' (A.X.map θ x) = B.X.map θ (h.g.app n x)
      exact ConcreteCategory.congr_hom (h.g.naturality θ) x
    · apply Subtype.ext
      erw [comp_val (A := B), comp_val (A := B), eqToHom_val (A := B), eqToHom_val (A := B), one_mul, mul_one]
      change h.φ.app n' (A.M.map θ f.1) = B.M.map θ (h.φ.app n f.1)
      exact ConcreteCategory.congr_hom (h.φ.naturality θ) f.1

/-- **The induced map of bars.** -/
def barMap (h : SActHom A B) : barB A ⟶ barB B :=
  (flipFunctor _ _ _).map (Functor.whiskerRight (actNat h) nerveFunctor)

variable (A)

/-! ### The bar of `M` acting on itself -/

/-- `M` acting on itself by left multiplication. -/
def selfAct (M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}) : SAct where
  M := M
  X := M ⋙ forget MonCat
  act n a x := a * (show M.obj n from x)
  one_act n x := one_mul (show M.obj n from x)
  mul_act n a b x := mul_assoc a b (show M.obj n from x)
  nat θ a _ := map_mul (M.map θ).hom a _

/-- `1` is initial in the action category of left multiplication. -/
def isInitial_one (M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}) (n : SimplexCategoryᵒᵖ) :
    IsInitial (C := ActCat (selfAct M) n) (show ActCat (selfAct M) n from (1 : M.obj n)) :=
  IsInitial.ofUniqueHom (fun y => ⟨show M.obj n from y, mul_one (show M.obj n from y)⟩)
    (fun y f => Subtype.ext (by
      have h := f.2
      change (show M.obj n from f.1) * (1 : M.obj n) = (show M.obj n from y) at h
      rw [mul_one] at h
      exact h))

/-- The map of the self bar to the point (outer index the action degree). -/
def barNToPt (M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}) : barN (selfAct M) ⟶ (Functor.const _).obj (Δ[0] : SSet.{1}) where
  app _ := toPt _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem wcontr_diag_self (M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}) :
    WContr (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (selfAct M))) := by
  have hcol := StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise
    (barNToPt M) (fun n => toPoint_weak_of_initial (isInitial_one M n))
  have hZ : ∀ n : SimplexCategoryᵒᵖ, Subsingleton ((Δ[0] : SSet.{1}).obj n) := fun _ =>
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective (by
      rw [SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv a),
        SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv b)])⟩
  have hpt : IsIso (toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{1})))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have := hZ n
    exact ⟨fun a b _ => Subsingleton.elim (α := (Δ[0] : SSet.{1}).obj n) a b,
      fun b => ⟨b, Subsingleton.elim (α := (Δ[0] : SSet.{1}).obj n) _ _⟩⟩
  have e : toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (selfAct M))) =
      (diagFlipIso (selfAct M)).hom ≫ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barNToPt M) ≫
        toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj
          ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{1}))) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso (diagFlipIso (selfAct M)).hom).comp
    (hcol.comp (SSetW.isWeakEquivalence_of_isIso _))

theorem acyclic_diag_self (M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}) :
    IntegralBar.Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (selfAct M))) :=
  IntegralBar.acyclic_of_wcontr (wcontr_diag_self M)

end StableAdams.McDuffSegalGroupCompletion.ActionBar
