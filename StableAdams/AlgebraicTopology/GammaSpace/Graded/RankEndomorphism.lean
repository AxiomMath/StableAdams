module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank-preserving endomorphisms in reduced coordinates

A rank-preserving endomorphism fixing a rank-one class acts only on the reduced
coordinate. Its fixed subgroup retains the fixed subgroup of that reduced action.
-/

noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting

variable {A : Type u} [AddCommGroup A] (r : A →+ ℤ) (f : A →+ A)
  (hr : r.comp f = r)

/-- The given endomorphism restricted to its invariant integral rank kernel. -/
def reducedEndomorphism : r.ker →+ r.ker where
  toFun a := ⟨f a.val, by
    have he := DFunLike.congr_fun hr a.val
    exact he.trans a.property⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.val b.val)

/-- The reduced action has the original endomorphism's value. -/
theorem reducedEndomorphism_val (a : r.ker) :
    (reducedEndomorphism r f hr a).val = f a.val := rfl

variable (t : A) (ht : r t = 1) (hf : f t = t)
include hf

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting
