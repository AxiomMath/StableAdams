module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.GrothendieckGroup
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Additive characteristics of finite projection cycles

A characteristic specified on actual finite projection matrices descends to
projection-cycle K₀ once it respects the three defining moves and block sum.
This is the interface needed to construct a top Chern-character coordinate;
it does not assert that such a characteristic exists or has any normalization.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Data for an additive characteristic of genuine finite projection cycles.
`step` includes partial-isometry equivalence, finite reindexing and zero
padding, the three moves used to define `KZero`. -/
structure CycleAdditiveCharacteristic (A : Type*) [NonUnitalSemiring A] [StarRing A]
    (G : Type*) [AddCommGroup G] where
  value : Cycle A → G
  zero : value 0 = 0
  add : ∀ p q : Cycle A, value (p + q) = value p + value q
  step : ∀ {p q : Cycle A}, Cycle.Step p q → value p = value q

namespace CycleAdditiveCharacteristic

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]
variable {G : Type*} [AddCommGroup G]

/-- The cycle characteristic respects every generated stable equivalence. -/
theorem rel (χ : CycleAdditiveCharacteristic A G) {p q : Cycle A}
    (h : Cycle.Rel p q) : χ.value p = χ.value q := by
  induction h with
  | rel _ _ h => exact χ.step h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Descent to the actual stable-projection monoid. -/
def toVMonoidHom (χ : CycleAdditiveCharacteristic A G) : VMonoid A →+ G where
  toFun := Quotient.lift χ.value (fun _ _ h => χ.rel h)
  map_zero' := χ.zero
  map_add' a b := Quotient.inductionOn₂ a b fun p q => χ.add p q

@[simp] theorem toVMonoidHom_mk (χ : CycleAdditiveCharacteristic A G) (p : Cycle A) :
    χ.toVMonoidHom (VMonoid.mk p) = χ.value p := rfl

/-- Group completion yields a characteristic on actual projection-cycle K₀. -/
def toKZeroHom (χ : CycleAdditiveCharacteristic A G) : KZero A →+ G :=
  Algebra.GrothendieckAddGroup.lift χ.toVMonoidHom

@[simp] theorem toKZeroHom_mk (χ : CycleAdditiveCharacteristic A G) (p : Cycle A) :
    χ.toKZeroHom (KZero.mk p) = χ.value p :=
  DFunLike.congr_fun
    (Algebra.GrothendieckAddGroup.lift.symm_apply_apply χ.toVMonoidHom)
    (VMonoid.mk p)

variable {B : Type*} [NonUnitalSemiring B] [StarRing B]
variable {H : Type*} [AddCommGroup H]

end CycleAdditiveCharacteristic

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
