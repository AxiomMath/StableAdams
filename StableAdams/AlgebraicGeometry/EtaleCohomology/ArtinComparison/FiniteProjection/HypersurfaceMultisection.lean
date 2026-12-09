module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hypersurface of a polynomial as a subset of `ℂᵐ × ℂ`

For `H ∈ ℂ[x₀, x₁, …, x_m]`:

* `HypS H`: the reduced hypersurface ring `ℂ[x] ⧸ √(H)`;
* `hyperD H`: the hypersurface `{(y, x₀) | H(x₀, y) = 0}` in `ℂᵐ × ℂ`, with fibre coordinate `x₀`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℂ)

/-- The reduced hypersurface ring `ℂ[x] ⧸ √(H)`. -/
abbrev HypS := MvPolynomial (Fin (m + 1)) ℂ ⧸ (Ideal.span {H}).radical

instance : IsReduced (HypS H) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- The hypersurface in `ℂᵐ × ℂ`, with fibre coordinate `x₀`. -/
def hyperD : Set ((Fin m → ℂ) × ℂ) := {p | MvPolynomial.eval (Fin.cons p.2 p.1 : Fin (m + 1) → ℂ) H = 0}

variable {H}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
