module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

namespace StableAdams

/-- For an element `a` of a group, `a ^ m = 1` implies `orderOf a ∣ m`. -/
theorem orderOf_dvd_of_pow_eq_one_group {G : Type*} [Group G] (a : G) (m : ℕ)
    (h : a ^ m = 1) : orderOf a ∣ m :=
  orderOf_dvd_of_pow_eq_one h

/-- If `a ^ m = 1` with `m > 0`, then `a` has finite order. -/
theorem isOfFinOrder_of_pow_eq_one_of_pos {G : Type*} [Group G] (a : G) (m : ℕ)
    (hm : 0 < m) (h : a ^ m = 1) : IsOfFinOrder a :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩

end StableAdams
