module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.StraightenedMapArrowChain
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first leg of the `κ` chain from the completed integral complex points

Prepending the Γ-level bridge `ptsBaseChangeRigS p eP` to the points-to-étale leg `η̃ ≫ α̃` gives the
first leg of the zigzag `rigSObjFCU p ℂ → Ét_p 𝓝(𝒮) ←z Ét_p 𝓝(𝒟¹) →τ̃ Ét_p GL(𝒟)` starting from the
actual completed complex points of the integral `(S, N)` system:

* `intToEt`: the first leg `ptsBaseChangeRigS ≫ η̃ ≫ α̃`;
* `gluedJInt`: the map `j : X̂ ⟶ Ét_p 𝓝(𝒟¹)` out of the straightened source of this zigzag, at every
  `(𝐧, I)`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime]
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (n : ℕ) (I : Vec n)

/-- The first forward leg from the integral points: the bridge, then `η̃ ≫ α̃`. -/
abbrev intToEt : rigSObjFCU p ℂ ⟶ etS p eE := ptsBaseChangeRigS p eP ≫ ptsToEt p eP eS eE

/-- The map `j : X̂ ⟶ Ét_p 𝓝(𝒟¹)` of the straightened integral glued zigzag. -/
abbrev gluedJInt :
    hat (secNat (intToEt p eP eS eE) n I) (secNat (rigZ (etF _ ⋙ ihom _) e₁ eE) n I) ⟶ (etEN p e₁).X.sec n I :=
  jM (secNat (intToEt p eP eS eE) n I) (secNat (rigZ (etF _ ⋙ ihom _) e₁ eE) n I)

end StableAdams.ArithmeticFractureSquare.PointNerve
