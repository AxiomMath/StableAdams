module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalSource
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FractureHypotheses
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.AllGrades
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `p`-localization clause on the topological models, with every disk-side input discharged

**`adams_pLocalizationTop_final`**: the actual zigzag of equivalences of Γ-spaces with rigid sections
`R(afsObj κ₂) ← afsObj κ₂ ← afsObj(τ̃^{top} ≫ η^{top}) → componentwisePLocalization(GL^{top})` (`adams_pLocalizationTop`), where
the rational homology equivalence of `τ̃^{top}` (`DiskSphere.ratTauTop_all`), the simple connectivity
(`DiskSphere.sc_topGL_all`) and the finite integral homology (`DiskSphere.fin_topGL_all` with `matrixFactorFin`) of the topological GL sections are all proved. The only remaining premises are the explicit
externals `ZWeak (singularAnalyticRealization 𝟭)` and `hzR` (`IsEquiv (rigZ (singularAnalyticRealization C_p⁰))`) and a vertex of each topological normalizer
section.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP.Et
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

variable (p : ℕ) [Fact p.Prime] (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))

/-- **The paper's topological fracture square is equivalent to the componentwise `p`-localization of the topological
GL points**, with only the explicit externals `ZWeak (singularAnalyticRealization 𝟭)`, `hzR` and the source vertices as premises. -/
theorem adams_pLocalizationTop_final (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    (x : ∀ n I S, (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌) :
    RigSObj.IsEquiv (Constr.ηR.app (afsObj (kapRow (unitTop p) eT eR₁ eR eR₃))) ∧
      RigSObj.IsEquiv (afsSrcTop p eT eT₁ eT₃ eR₁ eR eR₃) ∧
      RigSObj.IsEquiv (pLocHomTop p eT₁ eT₃ eR₃) :=
  adams_pLocalizationTop p eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR x
    (fun n I S => StableAdams.ArithmeticFractureSquare.DiskSphere.ratTauTop_all I eT₁ eT₃ S (x n I S))
    (fun n I S => StableAdams.ArithmeticFractureSquare.DiskSphere.sc_topGL_all I S (((tauTop eT₁ eT₃ n I).app S).app _ (x n I S)))
    (fun n I S k => StableAdams.ArithmeticFractureSquare.DiskSphere.fin_topGL_all I StableAdams.ArithmeticFractureSquare.DiskSphere.matrixFactorFin S
      (((tauTop eT₁ eT₃ n I).app S).app _ (x n I S)) k)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
