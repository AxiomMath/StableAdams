module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.StableConnectivity
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.SegalCondition
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantObject
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Negative connectivity and the original fracture cylinder

The actual Adams ladder supplies ambient specialness from the topological GL
Segal condition. The actual zero-section retraction then identifies the whole
cylinder in degree zero with the reduced difference cokernel times the integers.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.SuspensionSpectrumHomEquiv
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalInterval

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


local notation "R" => Constr.RF.obj (AFS.afsObj (AdamsTop.kapAn p E eP eS eE e₁ e₃))
local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "d₀" => stableDifference R₀ (GammaSpace.nablaMap f₀) 0
local notation "C₀" => parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀)

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- The ambient object is special through the actual Adams ladder and GL Segal condition. -/
theorem segalOriginalAmbient_isSpecial : (R).G.E.IsSpecial := by
  have hW := (AdamsLadder.adams_main_top p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).2.2.2.2.1
  exact isSpecial_of_segalWeak
    ((segalWeak_transfer hW).2 (segalWeak_componentwisePLocalization p _ (topGL_segalWeak eT₃)))

/-- Negative groups of the original zero-section spectrum vanish by its actual stable retraction. -/
theorem segalOriginal_stable_neg_subsingleton (k : ℤ) (hk : k < 0) :
    Subsingleton ((R₀).stableHomotopyGroup k) :=
  zero_nabla_stable_neg_subsingleton (R).X
    (segalOriginalAmbient_isSpecial p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
      hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT) k hk

/-- Every degree-zero class in the original cylinder is represented by its literal base. -/
theorem segalOriginal_cylinder_base_surjective :
    Function.Surjective (stableHomotopyGroupMap (base (𝟙 R₀) (GammaSpace.nablaMap f₀)) 0) := by
  have := segalOriginal_stable_neg_subsingleton p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT (0 - 1) (by omega)
  exact cylinder_base_surjective_of_subsingleton _ _ _

/-- The actual original difference cokernel is the whole degree-zero cylinder group. -/
def segalOriginalCylinderCokernelEquiv :
    (R₀).stableHomotopyGroup 0 ⧸ (d₀).range ≃+ (C₀).stableHomotopyGroup 0 :=
  zeroCylinderCokernelEquiv (R).X
    (segalOriginalAmbient_isSpecial p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
      hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT) f₀ 0 (by omega)

/-- The whole original-cylinder equivalence retains the literal base map. -/
theorem segalOriginalCylinderCokernelEquiv_mk (a : (R₀).stableHomotopyGroup 0) :
    segalOriginalCylinderCokernelEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
      hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT (QuotientAddGroup.mk' (d₀).range a) =
        stableHomotopyGroupMap (base (𝟙 R₀) (GammaSpace.nablaMap f₀)) 0 a := rfl

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
