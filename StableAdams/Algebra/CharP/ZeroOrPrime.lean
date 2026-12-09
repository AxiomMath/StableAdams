module

public import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace StableAdams

theorem domain_characteristic_dichotomy (A : Type*) [CommRing A] [IsDomain A] :
    (CharZero A ∨ ∃ r : ℕ, Fact r.Prime ∧ CharP A r) ∧
    (∀ (r : ℕ) [CharP A r] (m : ℕ), (m : A) = 0 ↔ r ∣ m) :=
  ⟨CharP.exists' A, fun r _ m => CharP.cast_eq_zero_iff A r m⟩

end StableAdams
