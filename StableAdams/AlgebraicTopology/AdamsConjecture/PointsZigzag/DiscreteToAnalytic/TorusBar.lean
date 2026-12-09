module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularBarComparison
public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ProductSemidirectModels
import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.TorusCohomologyComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-one Teichmüller bar comparison in the nerve models

For `p ≠ q`, the map `B(F̄_qˣ) → diag Sing B(ℂˣ)` (labels by the Teichmüller character, then constant singular
simplices) is a mod-`p` chain quasi-isomorphism (`chainQI_teichBar`), from
`isIso_homologyMap_barMap_theta` through the identification `bsingHom` of the singular bar.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (p : ℕ) [Fact p.Prime]

/-- **The rank-one Teichmüller bar comparison** `B(F̄_qˣ) → diag Sing B(ℂˣ)` is a mod-`p` chain
quasi-isomorphism for `p ≠ q`. -/
theorem chainQI_teichBar (hpq : p ≠ q) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI (ZMod p)
      ((trivTopCoord (G := Gdisc q) (G' := ℂˣ) (teichDisc E) continuous_of_discreteTopology).Ψ.ptDiagHom ≫
        csA (trivTopAct ℂˣ)) := by
  refine chainQI_discBar_of_barMap (ZMod p) (teichDisc E) continuous_of_discreteTopology ?_
  refine (quasiIso_iff _).2 fun m => (quasiIsoAt_iff_isIso_homologyMap _ m).2 ?_
  exact StableAdams.ArithmeticFractureSquare.FiniteFieldTorus.isIso_homologyMap_barMap_theta E p hpq m

end StableAdams.ArithmeticFractureSquare.PointNerve
