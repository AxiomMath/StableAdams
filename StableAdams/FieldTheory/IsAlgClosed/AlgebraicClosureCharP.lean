module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraic closures: characteristic and perfectness

The algebraic closure of a field `K` has the characteristic of `K` (`algebraicClosure_charP`), and
`AlgebraicClosure (ZMod q)` is algebraic over `ZMod q`, algebraically closed, of characteristic `q`
and perfect (`algebraicClosure_zmod_facts`).
-/

universe u

namespace StableAdams

/-- The algebraic closure of `K` has the same characteristic as `K`. -/
theorem algebraicClosure_charP (K : Type*) [Field K] (p : ℕ) [CharP K p] :
    CharP (AlgebraicClosure K) p :=
  inferInstance

/-- The facts apply to `k = \overline{𝔽_q}`. -/
theorem algebraicClosure_zmod_facts (q : ℕ) [Fact q.Prime] :
    Algebra.IsAlgebraic (ZMod q) (AlgebraicClosure (ZMod q)) ∧
      IsAlgClosed (AlgebraicClosure (ZMod q)) ∧
      CharP (AlgebraicClosure (ZMod q)) q ∧ PerfectField (AlgebraicClosure (ZMod q)) :=
  ⟨inferInstance, inferInstance, algebraicClosure_charP _ q, inferInstance⟩

end StableAdams
