module

public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels of `Hℤ` as simplicial abelian groups

For an abelian group `M`, `Vec M X = {a : X → M // a 0 = 0}` is an abelian group (`vecSubgroup`) and the
pushforward `push f` along a based map is additive (`push_add`). This gives

* `vecModule M : FinPt ⥤ ModuleCat ℤ` with underlying pointed functor `MonoidGamma.pointedFunctor M`;
* **`levelModule M n := sphere n ⋙ vecModule M`**, a simplicial `ℤ`-module.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Finset

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

variable (M : Type) [AddCommGroup M]

/-- `Vec M X` as an additive subgroup. -/
def vecSubgroup (X : FinPt) : AddSubgroup (X.Elt → M) where
  carrier := {a | a 0 = 0}
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; simp [ha, hb]
  zero_mem' := rfl
  neg_mem' {a} ha := by simp only [Set.mem_ofPred_eq] at *; simp [ha]

instance vecAddCommGroup (X : FinPt) : AddCommGroup (Vec M X) :=
  inferInstanceAs (AddCommGroup (vecSubgroup M X))

variable {M}

@[simp] theorem vec_add_val {X : FinPt} (a b : Vec M X) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem vec_zero_val {X : FinPt} : (0 : Vec M X).1 = 0 := rfl
@[simp] theorem vec_neg_val {X : FinPt} (a : Vec M X) : (-a).1 = -a.1 := rfl

theorem push_add {X Y : FinPt} (f : X ⟶ Y) (a b : Vec M X) : push f (a + b) = push f a + push f b := by
  refine Subtype.ext (funext fun s => ?_)
  by_cases hs : s = 0
  · simp [push, hs]
  · simp only [vec_add_val, Pi.add_apply, push_apply_ne _ _ hs, Finset.sum_add_distrib]

theorem push_zero {X Y : FinPt} (f : X ⟶ Y) : push f (0 : Vec M X) = 0 := by
  refine Subtype.ext (funext fun s => ?_)
  by_cases hs : s = 0
  · simp [push, hs]
  · simp [push_apply_ne _ _ hs]

/-- The additive pushforward. -/
def pushHom {X Y : FinPt} (f : X ⟶ Y) : Vec M X →+ Vec M Y where
  toFun := push f
  map_zero' := push_zero f
  map_add' := push_add f

variable (M)

/-- `X ↦ Vec M X` as a functor to `ℤ`-modules. -/
def vecModule : FinPt ⥤ ModuleCat.{0} ℤ where
  obj X := ModuleCat.of ℤ (Vec M X)
  map f := ModuleCat.ofHom (pushHom f).toIntLinearMap
  map_id X := by ext a : 2; exact push_id a
  map_comp f g := by ext a : 2; exact push_comp f g a

/-- **The simplicial `ℤ`-module of the `n`-th level.** -/
abbrev levelModule (n : ℕ) : SimplicialObject (ModuleCat.{0} ℤ) := sphere n ⋙ vecModule M

theorem levelModule_map_apply (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (v : (levelModule M n).obj K) : ((levelModule M n).map θ).hom v = push ((sphere n).map θ) v := rfl

end StableAdams.ConnectiveComplexKTheory.HZ
