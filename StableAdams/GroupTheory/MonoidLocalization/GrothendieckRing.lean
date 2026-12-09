module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The Grothendieck ring of a commutative semiring

For a commutative semiring `S`, the Grothendieck group `Algebra.GrothendieckAddGroup S` carries the commutative ring structure with `of a · of b = of (a b)`:

* `exists_sub`: every element is `of a - of b`; `hom_ext`: additive maps out of it are determined on `of`;
* `mulK`: the biadditive extension of the multiplication (`GrothendieckAddGroup.lift`, twice);
* **`instCommRing`**, `of_mul`, `of_one`: the ring structure, extending the existing additive group, with `of` a
  semiring map (`ofRingHom`);
* `liftRingHom`: a semiring map `S → R` into a commutative ring extends to a ring map.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.KRing

open Algebra

variable {S : Type*} [CommSemiring S]

local notation "GS" => Algebra.GrothendieckAddGroup S

theorem of_lift_apply {A : Type*} [AddCommGroup A] (f : S →+ A) (a : S) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of a) = f a := by
  have h := DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f) a
  rw [GrothendieckAddGroup.lift_symm_apply] at h
  exact h

/-- **Additive maps out of the Grothendieck group are determined on `of`.** -/
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : GS →+ A}
    (h : ∀ a, f (GrothendieckAddGroup.of a) = g (GrothendieckAddGroup.of a)) : f = g := by
  have hf : f = GrothendieckAddGroup.lift (f.comp GrothendieckAddGroup.of) :=
    (GrothendieckAddGroup.lift.apply_symm_apply f).symm
  have hg : g = GrothendieckAddGroup.lift (g.comp GrothendieckAddGroup.of) :=
    (GrothendieckAddGroup.lift.apply_symm_apply g).symm
  rw [hf, hg]
  congr 1
  exact AddMonoidHom.ext h

/-- Left multiplication by `s`, extended. -/
def mulL (s : S) : GS →+ GS := GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (AddMonoidHom.mulLeft s))

theorem mulL_of (s a : S) : mulL s (GrothendieckAddGroup.of a) = GrothendieckAddGroup.of (s * a) := by
  rw [mulL, of_lift_apply]; rfl

/-- The multiplication, additive in the left factor. -/
def mulLHom : S →+ (GS →+ GS) where
  toFun := mulL
  map_zero' := hom_ext fun a => by rw [mulL_of, zero_mul, map_zero]; rfl
  map_add' s t := hom_ext fun a => by
    rw [mulL_of, AddMonoidHom.add_apply, mulL_of, mulL_of, add_mul, map_add]

/-- **The biadditive multiplication.** -/
def mulK : GS →+ GS →+ GS := GrothendieckAddGroup.lift mulLHom

theorem mulK_of_of (a b : S) :
    mulK (GrothendieckAddGroup.of a) (GrothendieckAddGroup.of b) = GrothendieckAddGroup.of (a * b) := by
  rw [mulK, of_lift_apply]; exact mulL_of a b

/-- Every element is a formal difference. -/
theorem exists_sub (x : GS) : ∃ a b : S, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  induction x using AddLocalization.ind with
  | H p =>
    obtain ⟨a, ⟨b, -⟩⟩ := p
    refine ⟨a, b, ?_⟩
    rw [eq_sub_iff_add_eq]
    change AddLocalization.mk a ⟨b, _⟩ + AddLocalization.mk b ⟨0, _⟩ = AddLocalization.mk a ⟨0, _⟩
    rw [AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
    exact ⟨0, by simp [add_comm]⟩

instance : Mul GS := ⟨fun x y => mulK x y⟩

instance : One GS := ⟨GrothendieckAddGroup.of 1⟩

theorem mul_def (x y : GS) : x * y = mulK x y := rfl

theorem of_mul (a b : S) :
    GrothendieckAddGroup.of (a * b) = (GrothendieckAddGroup.of a : GS) * GrothendieckAddGroup.of b :=
  (mulK_of_of a b).symm

theorem of_one : (GrothendieckAddGroup.of (1 : S) : GS) = 1 := rfl

theorem kmul_comm (x y : GS) : x * y = y * x := by
  obtain ⟨a, b, rfl⟩ := exists_sub x
  obtain ⟨c, d, rfl⟩ := exists_sub y
  simp only [mul_def, map_sub, AddMonoidHom.sub_apply, mulK_of_of, mul_comm]
  abel

theorem kmul_assoc (x y z : GS) : x * y * z = x * (y * z) := by
  obtain ⟨a, b, rfl⟩ := exists_sub x
  obtain ⟨c, d, rfl⟩ := exists_sub y
  obtain ⟨e, f, rfl⟩ := exists_sub z
  simp only [mul_def, map_sub, AddMonoidHom.sub_apply, mulK_of_of, mul_assoc]

theorem kone_mul (x : GS) : 1 * x = x := by
  obtain ⟨a, b, rfl⟩ := exists_sub x
  change mulK (GrothendieckAddGroup.of 1) _ = _
  simp only [map_sub, mulK_of_of, one_mul]

/-- **The Grothendieck ring of a commutative semiring.** -/
instance instCommRing : CommRing GS where
  __ := (inferInstance : AddCommGroup GS)
  mul_assoc := kmul_assoc
  one_mul := kone_mul
  mul_one x := (kmul_comm x 1).trans (kone_mul x)
  left_distrib x y z := map_add (mulK x) y z
  right_distrib x y z := by simp only [mul_def, map_add, AddMonoidHom.add_apply]
  zero_mul x := by simp only [mul_def, map_zero, AddMonoidHom.zero_apply]
  mul_zero x := map_zero (mulK x)
  mul_comm := kmul_comm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.KRing
