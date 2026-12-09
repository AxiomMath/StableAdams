module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral rank coordinates

A class of rank one gives explicit additive coordinates consisting of the
rank-zero remainder and the integral rank. This uses no generation hypothesis.
-/

open CategoryTheory
noncomputable section
universe u v
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting

variable {A : Type u} [AddCommGroup A] (r : A →+ ℤ) (t : A) (ht : r t = 1)

/-- The rank-zero remainder after subtracting the actual rank multiple. -/
def rankZeroPart : A →+ r.ker where
  toFun a := ⟨a - r a • t, by
    change r (a - r a • t) = 0
    rw [map_sub, map_zsmul, ht]
    simp⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by
    apply Subtype.ext
    change a + b - r (a + b) • t = (a - r a • t) + (b - r b • t)
    rw [map_add, add_zsmul]
    abel

/-- The cyclic subgroup has a unique element of any specified integral rank. -/
theorem rankCoordinates_zero_iff (a : A) :
    rankZeroPart r t ht a = 0 ↔ a = r a • t := by
  constructor
  · intro h
    have hz : a - r a • t = 0 := congrArg Subtype.val h
    exact sub_eq_zero.mp hz
  · intro h
    apply Subtype.ext
    change a - r a • t = 0
    exact sub_eq_zero.mpr h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting
