module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-field cardinality and the multiplicative exponent

`FiniteField.card E q` (for `Field E`, `Fintype E`, `CharP E q`) gives
`∃ n : ℕ+, q.Prime ∧ Fintype.card E = q ^ n`, i.e. positive exponent, primality of the
characteristic *and* the cardinality equation. Accordingly
`finiteField_prime_and_card_eq_pow_and_pow_card_sub_one_eq_one` has no
`Fact q.Prime` hypothesis (arbitrary universe, `[Finite E]`) and exports primality as well.
Note: Mathlib's local notation `q = Fintype.card K` in `FiniteField` is not the characteristic;
here `q` is always the characteristic.
-/

namespace StableAdams

/-- A finite field with `CharP E q` has prime characteristic `q`, `q ^ d` elements for some
`d > 0`, and every nonzero element `a` satisfies `a ^ (q ^ d - 1) = 1`. No `Fact q.Prime`
assumption: primality is derived from `FiniteField.card`. -/
theorem finiteField_prime_and_card_eq_pow_and_pow_card_sub_one_eq_one (E : Type*) [Field E]
    [Finite E] (q : ℕ) [CharP E q] :
    q.Prime ∧ ∃ d : ℕ, 0 < d ∧ Nat.card E = q ^ d ∧ ∀ a : E, a ≠ 0 → a ^ (q ^ d - 1) = 1 := by
  haveI := Fintype.ofFinite E
  obtain ⟨n, hq, hcard⟩ := FiniteField.card E q
  refine ⟨hq, n.val, n.pos, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; exact hcard
  · intro a ha
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one a ha

/-- A finite field of prime characteristic `q` has `q ^ d` elements for some `d > 0`, and every
nonzero element `a` satisfies `a ^ (q ^ d - 1) = 1`. Specialization of
`finiteField_prime_and_card_eq_pow_and_pow_card_sub_one_eq_one` (the `Fact q.Prime` hypothesis is
not needed). -/
theorem finiteField_card_eq_pow_and_pow_card_sub_one_eq_one (E : Type*) [Field E] [Finite E]
    (q : ℕ) [Fact q.Prime] [CharP E q] :
    ∃ d : ℕ, 0 < d ∧ Nat.card E = q ^ d ∧ ∀ a : E, a ≠ 0 → a ^ (q ^ d - 1) = 1 :=
  (finiteField_prime_and_card_eq_pow_and_pow_card_sub_one_eq_one E q).2

end StableAdams
