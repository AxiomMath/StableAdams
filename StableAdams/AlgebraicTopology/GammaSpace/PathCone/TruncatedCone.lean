module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.OrderedComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The faces of an ordered face complex

For an ordered face complex `Kc : OrdComplex m`, `ND Kc r` is the type of nondegenerate
`r`-simplices of its simplicial set `Kc.K`, the `r`-faces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone.OrdT

open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp
  StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone

variable {m : ℕ} {Kc : OrdComplex m}

/-- The nondegenerate `r`-simplices (the `r`-faces). -/
abbrev ND (Kc : OrdComplex m) (r : ℕ) := (Kc.K.{u + 1}).nonDegenerate r

variable (d : Kc.K.{u + 1} ⟶ SimplicialNerve GammaSpace.{u})

variable (B : GammaSpace.{u})

variable {d B}

end StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone.OrdT

end
