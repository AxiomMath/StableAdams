module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.IntegralZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.FrobeniusGaloisAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward leg out of the completed finite-field points

In the paper's finite chain of Γ-spaces with rigid sections (`RigSObj.{1}`)

`(𝓑𝓝^{top})^_p ←ι^{top} 𝓑𝓝(F̄_q)^_p →(ι̂ ≫ bridge ≫ η̃ ≫ α̃) Ét_p 𝓝(𝒮) ←z Ét_p 𝓝(𝒟¹) →τ̃ Ét_p GL(𝒟)`

this file treats the forward leg out of `𝓑𝓝(F̄_q)^_p`:

* `finToEt`: the leg `ι̂ ≫ bridge ≫ η̃ ≫ α̃`, the completed discrete Teichmüller arrow `teichRigSCU`
  followed by `intToEt`;
* `finToEt_frob`: it intertwines the completed Frobenius with semilinear Galois action of `E.ψ⁻¹`
  before `η̃ ≫ α̃` (from `frob_gal_rigS`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (hpq : p ≠ q)
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (n : ℕ) (I : Vec n)

/-- The forward leg out of the completed finite-field points: `ι̂ ≫ bridge ≫ η̃ ≫ α̃`. -/
abbrev finToEt : rigSObjFCU p (Fqbar q) ⟶ etS p eE := teichRigSCU p E ≫ intToEt p eP eS eE

/-- **Frobenius on the finite-field leg**: before `η̃ ≫ α̃`, the leg out of `𝓑𝓝(F̄_q)^_p` turns the completed
Frobenius into semilinear Galois action of `E.ψ⁻¹`. -/
theorem finToEt_frob :
    teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫ galEtRigS p (E.ψ⁻¹ : Gal ℂ) eP ≫ ptsToEt p eP eS eE =
      labRigSCU p (frobenius (Fqbar q) q) ≫ finToEt p E eP eS eE := by
  have h := congrArg (· ≫ ptsToEt p eP eS eE) (frob_gal_rigS p E eP)
  simp only [Category.assoc] at h
  exact h

end StableAdams.ArithmeticFractureSquare.PointNerve
