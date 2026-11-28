module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.RankTransport
import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableRank
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral classification of the original zero-section stable group

The actual Adams ladder transports the localized GL grading calculation to
its prescribed original base. Integral rank detects every stable class there.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalInterval SegalIntegerRank

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- Literal integral rank classifies the original zero-section stable degree-zero group. -/
theorem segalOriginalRank_bijective : Function.Bijective r₀ := by
  obtain ⟨e, he⟩ := segalOriginalRankEquiv_localizedGL p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  have hb := (localizedGL_zero_gradingRank_bijective p eT₃).comp e.bijective
  have hf : (fun a => gradingRank
      (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X.zeroGraded (e a)) = r₀ := funext he
  rw [← hf]
  exact hb

local notation "hr" => segalOriginalRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- There is no nonzero rank-zero stable class on the prescribed original base. -/
theorem segalOriginalRankKernel_subsingleton : Subsingleton (r₀).ker :=
  ⟨fun a b => Subtype.ext ((hr).1 (a.property.trans b.property.symm))⟩

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
