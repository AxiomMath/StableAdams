module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic

@[expose] public section

/-!
# Transport of simplices of standard simplices between universes

`trS` transports a simplex of a standard simplex from one universe to another through
`SSet.stdSimplex.objEquiv`, and `cylTr` does the same for a simplex of `Δ[r] ⊗ Δ[n]`.
-/

noncomputable section

universe w t

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Totalization

universe a b

/-- Transport of a simplex of a standard simplex between universes. -/
abbrev trS {n : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : (stdSimplex.{a}.obj n).obj k) :
    (stdSimplex.{b}.obj n).obj k :=
  stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)

/-- Transport of a simplex of `Δ[r] ⊗ Δ[n]` between universes. -/
abbrev cylTr {r n : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : ((cyl.{a}.obj r).obj n).obj k) :
    ((cyl.{b}.obj r).obj n).obj k :=
  (Prod.mk (trS x.1) (trS x.2) : (stdSimplex.{b}.obj r).obj k × (stdSimplex.{b}.obj n).obj k)

variable (Z : CosimplicialObject SSet.{w})

end HolimTot

end StableAdams.EtaleHomotopyType
