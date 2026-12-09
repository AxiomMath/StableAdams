module

public import StableAdams.CategoryTheory.Operad.Topological
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arity pieces of the free-algebra spaces

For a native operad `P` (`ConstantPositiveRunCompletion.OpCells.TopOperad`) and a space `Z`,
`Pc P Z r` is the `k`-product `P(r) ×ₖ Z^r` and `Sg P Z` is the coproduct of the `Pc P Z r` over
all arities `r`.
-/

open CategoryTheory Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.OpTop

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.TopModel StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.OpCells

/-! ### The arity pieces -/

variable (P : TopOperad.{u})

/-- The arity pieces `P(r) ×ₖ Z^r`. -/
abbrev Pc (Z : Type u) [TopologicalSpace Z] (r : ℕ) : Type u :=
  KSpace (car (P.O r) × (Fin r → Z))

/-- The coproduct of the arity pieces. -/
abbrev Sg (Z : Type u) [TopologicalSpace Z] : Type u := Σ r : ℕ, Pc P Z r

variable {P}

end StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.OpTop
