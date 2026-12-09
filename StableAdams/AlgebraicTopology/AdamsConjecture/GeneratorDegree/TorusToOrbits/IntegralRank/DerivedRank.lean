module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedStableGroup
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral rank on the actual spectral-derived original cylinder

The original integral coordinate and positive affine-closing generator are
transported through the actual stable augmentation/collapse roof.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.FreeSequentialSpectra StableAdams.MappingTorusLoopClass StableAdams.HomotopyCoequalizerBoundary StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.SectionedFibrationClassification.BFGamma
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval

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
  (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "Q₀" => GammaSpace.nabla (gammaCylinder (𝟙 B₀) f₀)
local notation "D₀" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj
  (parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable)
    (𝟙 (GammaSpace.nabla B₀)) (GammaSpace.nablaMap f₀))
local notation "d" => endomorphismDerivedStableEquiv f₀ 1
local notation "ρe" => segalOriginalOrdinaryRankEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy
local notation "ρ" => AddMonoidHom.comp (segalOriginalRank p E eP eS eE e₁ e₃)
  (AddCommGrpCat.Hom.hom (segalPositiveBoundary f₀))
local notation "L" => segalRankOneEdgeClosing p E eP eS eE e₁ e₃
  (gammaBase (𝟙 B₀) f₀) (gammaEndomorphismEdge f₀) y cy

/-- The original integral rank on the actual spectral-derived coequalizer group. -/
def segalOriginalDerivedRankEquiv : (D₀).stableHomotopyGroup 1 ≃+ ℤ :=
  (d).symm.trans ρe

local notation "σ" => segalOriginalDerivedRankEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

/-- The positive generator is the actual transported original affine-closing trace. -/
def segalDerivedClosingGenerator : (D₀).stableHomotopyGroup 1 :=
  d (stableTrace Q₀ L)

local notation "g₀" => segalDerivedClosingGenerator p E eP eS e₁ eE e₃ y cy

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- Every actual derived class is its integral rank times the transported positive generator. -/
theorem segalOriginalDerived_eq_rank_zsmul (a : (D₀).stableHomotopyGroup 1) :
    a = σ a • g₀ := by
  have h := segalOriginalOrdinary_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy
    ((d).symm a)
  have hd := congrArg d h
  rw [AddEquiv.apply_symm_apply, map_zsmul] at hd
  exact hd

/-- The inverse integral coordinate keeps the actual original positive-loop orientation. -/
theorem segalOriginalDerivedRankEquiv_symm (n : ℤ) : (σ).symm n = n • g₀ := by
  have h := segalOriginalDerived_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy
    ((σ).symm n)
  simpa only [AddEquiv.apply_symm_apply] using h

/-- The actual transported affine-closing generator has positive integral rank one. -/
theorem segalOriginalDerivedRankEquiv_generator : σ g₀ = 1 := by
  have h := segalOriginalDerivedRankEquiv_symm p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy 1
  simpa only [one_zsmul, AddEquiv.apply_symm_apply] using (congrArg σ h).symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
