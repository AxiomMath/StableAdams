module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The straightened finite-field zigzag on the realization row

The realization row has the tail `𝓑𝓝^{top}(𝒮)^_p ←z 𝓑𝓝^{top}(𝒟¹)^_p →τ̃ 𝓑GL^{top}(𝒟)^_p` (Γ-spaces
of `singularAnalyticRealization C_p`). Starting it from the completed finite-field points through
`finToReal` gives the zigzag

`𝓑𝓝(F̄_q, 𝒮)^_p →finToReal 𝓑𝓝^{top}(𝒮)^_p ←z 𝓑𝓝^{top}(𝒟¹)^_p →τ̃ 𝓑GL^{top}(𝒟)^_p`,

and `jFin` is the map `j_F : X̂ ⟶ 𝓑𝓝^{top}(𝒟¹)^_p` out of its straightened source, at every
`(𝐧, I)`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (n : ℕ) (I : Vec n)

/-- The map `j_F : X̂ ⟶ 𝓑𝓝^{top}(𝒟¹)^_p` of the straightened finite-field zigzag. -/
abbrev jFin :
    hat (secNat (finToReal p e eR E) n I) (secNat (rigZ (singularAnalyticRealization _) eR₁ eR) n I) ⟶
      (rowEN (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁).X.sec n I :=
  jM (secNat (finToReal p e eR E) n I) (secNat (rigZ (singularAnalyticRealization _) eR₁ eR) n I)

end StableAdams.ArithmeticFractureSquare.PointNerve
