module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (X : SmashPow.PtSSet.{u})

def tensorV (x y : GV X) : GV X :=
  ⟨x.1 + y.1, tV X x.2 y.2⟩

def unitV : GV X := ⟨0, rpt X 0⟩

theorem tensorV_unit_left (y : GV X) : tensorV X (unitV X) y = y :=
  tV_unit_left y.1 (rpt X 0) y.2

theorem tensorV_unit_right (x : GV X) : tensorV X x (unitV X) = x :=
  tV_unit_right x.1 x.2 (rpt X 0)

theorem tensorV_zero_left (i : ℕ) (x : RV X i) (hi : i = 0) (y : GV X) :
    tensorV X ⟨i, x⟩ y = y := by
  subst i
  exact tV_unit_left y.1 x y.2

theorem tensorV_assoc (x y z : GV X) :
    tensorV X (tensorV X x y) z = tensorV X x (tensorV X y z) :=
  tV_assoc x.1 y.1 z.1 x.2 y.2 z.2

def listTensor {α : Type*} (I : α → ℕ) (v : ∀ a, RV X (I a)) : List α → GV X
  | [] => unitV X
  | a :: l => tensorV X ⟨I a, v a⟩ (listTensor I v l)

theorem listTensor_filter_positive {α : Type*} (I : α → ℕ) (v : ∀ a, RV X (I a)) :
    ∀ l, listTensor X I v (l.filter (fun a => 0 < I a)) = listTensor X I v l
  | [] => rfl
  | a :: l => by
    by_cases h : 0 < I a
    · simp [List.filter_cons, h, listTensor, listTensor_filter_positive I v l]
    · have hz : I a = 0 := Nat.eq_zero_of_not_pos h
      simp [List.filter_cons, h, listTensor, listTensor_filter_positive I v l,
        tensorV_zero_left X (I a) (v a) hz]

end StableAdams.PrincipalizationUnitCorrection
