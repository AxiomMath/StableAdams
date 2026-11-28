module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Simplicial
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bisimplicial schemes over a simplicial scheme, lifted to a base

Let `X : SimplicialObject (Over B)` be a simplicial scheme over a base scheme `B`, with underlying
simplicial scheme `Xs = X ⋙ Over.forget B`. A bisimplicial scheme `D` with an augmentation
`a : D ⟶ Xs ⋙ const` (row `n` lies over `X_n`) lifts to a bisimplicial object of `Over B`:
`liftOver D a` has `(n, m)`-term `D_{n,m} ⟶ X_n ⟶ B`.

* `liftOver`, `liftOverMap`: the lift and its functoriality in maps of augmented bisimplicial
  schemes;
* `augOver`: the lifted augmentation `liftOver D a ⟶ X ⋙ const`;
* `hypAug S`: the augmentation of the bisimplicial scheme of a pointed rigid hypercovering
  (`SimplicialRigidHypercover.bisimplicial`);
* `cechAug U`: the augmentation of the bisimplicial Čech scheme `U.arrows ⋙ cechNerve` of a
  simplicial rigid cover, from Mathlib's augmented Čech nerve;
* `toCechBisimplicial_aug`: the comparison `toCechBisimplicial S` is a map of augmented
  bisimplicial schemes, `toCechBisimplicial S ≫ cechAug (cover₀ S) = hypAug S`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace LiftOver

variable {B : Scheme.{u}} (X : SimplicialObject (Over B))

/-- The underlying simplicial scheme. -/
abbrev Xs : SimplicialObject Scheme.{u} := X ⋙ Over.forget B

/-- The simplicial scheme as a bisimplicial scheme constant in the second variable. -/
abbrev constS : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u} :=
  Xs X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The simplicial object over `B` as a bisimplicial object constant in the second variable. -/
abbrev constO : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B :=
  X ⋙ Functor.const SimplexCategoryᵒᵖ

variable {X}

section lift

variable (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}) (a : D ⟶ constS X)

@[reassoc]
lemma a_vert {n : SimplexCategoryᵒᵖ} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    (D.obj n).map θ ≫ (a.app n).app m' = (a.app n).app m := by
  have := (a.app n).naturality θ
  simpa using this

@[reassoc]
lemma a_horiz {n n' : SimplexCategoryᵒᵖ} (α : n ⟶ n') (m : SimplexCategoryᵒᵖ) :
    (D.map α).app m ≫ (a.app n').app m = (a.app n).app m ≫ (Xs X).map α := by
  have := congrArg (fun t => t.app m) (a.naturality α)
  simpa using this

/-- **The lift of an augmented bisimplicial scheme to `Over B`.** -/
def liftOver : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B where
  obj n :=
    { obj m := Over.mk ((a.app n).app m ≫ (X.obj n).hom)
      map θ := Over.homMk ((D.obj n).map θ) (by
        change (D.obj n).map θ ≫ (a.app n).app _ ≫ (X.obj n).hom = _
        rw [a_vert_assoc]
        rfl)
      map_id m := by ext : 1; simp
      map_comp θ θ' := by ext : 1; simp }
  map {n n'} α :=
    { app m := Over.homMk ((D.map α).app m) (by
        change (D.map α).app m ≫ (a.app n').app m ≫ (X.obj n').hom = _
        rw [a_horiz_assoc]
        change (a.app n).app m ≫ (X.map α).left ≫ (X.obj n').hom = _
        rw [Over.w]
        rfl)
      naturality m m' θ := by
        ext : 1
        exact (D.map α).naturality θ }
  map_id n := by
    ext m : 2
    exact congrArg (fun t => t.app m) (D.map_id n)
  map_comp α β := by
    ext m : 2
    exact congrArg (fun t => t.app m) (D.map_comp α β)

lemma liftOver_obj_obj_left (n m : SimplexCategoryᵒᵖ) :
    (((liftOver D a).obj n).obj m).left = (D.obj n).obj m := rfl

/-- **The lifted augmentation.** -/
def augOver : liftOver D a ⟶ constO X where
  app n :=
    { app m := Over.homMk ((a.app n).app m) rfl
      naturality m m' θ := by
        ext : 1
        exact a_vert D a θ }
  naturality n n' α := by
    ext m : 2
    exact a_horiz D a α m

variable {D a} in
/-- The lift of a map of augmented bisimplicial schemes. -/
def liftOverMap {D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}} {a' : D' ⟶ constS X}
    (f : D ⟶ D') (hf : f ≫ a' = a) : liftOver D a ⟶ liftOver D' a' where
  app n :=
    { app m := Over.homMk ((f.app n).app m) (by
        change (f.app n).app m ≫ (a'.app n).app m ≫ (X.obj n).hom = (a.app n).app m ≫ _
        rw [← hf]
        rfl)
      naturality m m' θ := by
        ext : 1
        exact (f.app n).naturality θ }
  naturality n n' α := by
    ext m : 2
    exact congrArg (fun t => t.app m) (f.naturality α)

lemma liftOverMap_augOver {D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}}
    {a' : D' ⟶ constS X} (f : D ⟶ D') (hf : f ≫ a' = a) :
    liftOverMap f hf ≫ augOver D' a' = augOver D a := by
  ext n m : 3
  exact congrArg (fun t => (t.app n).app m) hf

end lift

/-! ### The hypercover and Čech augmentations -/

variable {Ω : Type u} [Field Ω]

/-- The augmentation of the bisimplicial scheme of a pointed rigid hypercovering of `Xs`. -/
def hypAug (S : SimplicialRigidHypercover Ω (Xs X)) :
    SimplicialRigidHypercover.bisimplicial S ⟶ constS X where
  app n :=
    { app m := ((S.hc n.unop).W.obj m).hom
      naturality m m' θ := by
        change ((S.hc n.unop).W.map θ).left ≫ ((S.hc n.unop).W.obj m').hom =
          ((S.hc n.unop).W.obj m).hom ≫ 𝟙 _
        rw [Over.w]
        exact (Category.comp_id _).symm }
  naturality n n' α := by
    ext m
    exact (S.str α.unop).hover m

lemma bisimplicialMap_hypAug {S S' : SimplicialRigidHypercover Ω (Xs X)} (f : S ⟶ S') :
    SimplicialRigidHypercover.bisimplicialMap f ≫ hypAug S' = hypAug S := by
  ext n m
  exact Over.w ((f.c n.unop).f.app m)

/-- The augmentation of the bisimplicial Čech scheme of a simplicial rigid cover of `Xs`. -/
def cechAug (U : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω (Xs X)) :
    U.arrows ⋙ SimplicialObject.cechNerve ⟶ constS X where
  app n := ((U.arrows.obj n).augmentedCechNerve).hom
  naturality n n' α := by
    have := ((SimplicialObject.augmentedCechNerve).map (U.arrows.map α)).w
    ext m
    exact congrArg (fun t => t.app m) this

lemma arrowsMap_cechAug {U U' : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω (Xs X)} (f : U ⟶ U') :
    Functor.whiskerRight (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap f)
      SimplicialObject.cechNerve ≫ cechAug U' = cechAug U := by
  ext n m
  have := ((SimplicialObject.augmentedCechNerve).map
    ((StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap f).app n)).w
  exact (congrArg (fun t => t.app m) this).trans (Category.comp_id _)

lemma toCechNerve_aug {Y : Scheme.{u}} (R : RigidHypercover Ω Y) (m : SimplexCategoryᵒᵖ) :
    R.toCechNerve.app m ≫ ((Arrow.mk R.A₀.totalMap).augmentedCechNerve).hom.app m =
      (R.W.obj m).hom := by
  have := ((SimplicialObject.cechNerveAdjunction.homEquiv _ _) R.arrow₀).w
  exact (congrArg (fun t => t.app m) this).trans (Category.comp_id _)

/-- **The hypercover-to-Čech comparison is a map of augmented bisimplicial schemes.** -/
lemma toCechBisimplicial_aug (S : SimplicialRigidHypercover Ω (Xs X)) :
    SimplicialRigidHypercover.toCechBisimplicial S ≫
      cechAug (SimplicialRigidHypercover.cover₀.obj S) = hypAug S := by
  ext n m
  exact toCechNerve_aug (S.hc n.unop) m

end LiftOver

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace LiftOver

variable {B : Scheme.{u}} {X Y : SimplicialObject (Over B)} (f : Y ⟶ X)

/-- The underlying map of simplicial schemes. -/
abbrev fs : Xs Y ⟶ Xs X := Functor.whiskerRight f (Over.forget B)

variable {D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}} {a : D ⟶ constS Y}
  {D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}} {a' : D' ⟶ constS X}

end LiftOver

end StableAdams.EtaleHomotopyType
