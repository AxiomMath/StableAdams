module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.EnrichedEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.UniversalEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.EnrichedEdgeEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.ZeroSectionClassification
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Generator
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.UniversalCylinder
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral coordinates on the actual ordinary Γ cylinder

The identity-endpoint ordinary pushout comparison is an isomorphism of the
literal spectra. Its positive boundary and integral rank classify the whole
original Γ-cylinder group, with the actual affine-closing loop as generator.
This comparison does not involve a derived or cofibrant replacement.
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
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual identity-endpoint ordinary pushout comparison is an isomorphism. -/
theorem endomorphismComparison_isIso {B : GammaSpace.{u}} (f : B ⟶ B) :
    IsIso (endomorphismComparison f) := by
  exact (nabla_endomorphismSpan_isPushout f).isoPushout.isIso_inv

attribute [instance] endomorphismComparison_isIso

/-- The ordinary comparison induces a bijection in every literal stable degree. -/
theorem endomorphismComparison_stable_bijective {B : GammaSpace.{u}}
    (f : B ⟶ B) (n : ℤ) : Function.Bijective (stableHomotopyGroupMap (endomorphismComparison f) n) := by
  change Function.Bijective ((stableFunctor n).map (endomorphismComparison f))
  exact ConcreteCategory.bijective_of_isIso _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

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
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "Q₀" => GammaSpace.nabla (gammaCylinder (𝟙 B₀) f₀)
local notation "rc" => segalRankOneCylinderRank f₀
  (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
local notation "ρ" => AddMonoidHom.comp (segalOriginalRank p E eP eS eE e₁ e₃)
  (AddCommGrpCat.Hom.hom (segalPositiveBoundary f₀))
local notation "L" => segalRankOneEdgeClosing p E eP eS eE e₁ e₃
  (gammaBase (𝟙 B₀) f₀) (gammaEndomorphismEdge f₀) y cy
local notation "cmp" => endomorphismComparison f₀

/-- Positive boundary is bijective on the entire original ordinary Γ-cylinder group. -/
theorem segalOriginalOrdinaryBoundary_bijective :
    Function.Bijective (segalPositiveBoundary f₀) := by
  have hc := endomorphismComparison_stable_bijective f₀ 1
  have hb := segalOriginalPositiveBoundary_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hc.2 a
    obtain ⟨z, rfl⟩ := hc.2 b
    apply congrArg (stableHomotopyGroupMap cmp 1)
    apply hb.1
    simpa only [← ConcreteCategory.comp_apply,
      endomorphismComparison_positiveBoundary] using hab
  · intro a
    obtain ⟨x, hx⟩ := hb.2 a
    refine ⟨stableHomotopyGroupMap cmp 1 x, ?_⟩
    simpa only [← ConcreteCategory.comp_apply,
      endomorphismComparison_positiveBoundary] using hx

/-- Actual integral rank after the actual Γ boundary is bijective onto the integers. -/
theorem segalOriginalOrdinaryRank_bijective : Function.Bijective ρ :=
  (segalOriginalRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).comp
      (segalOriginalOrdinaryBoundary_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
        eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy)

/-- Integral coordinates on the literal ordinary Γ-cylinder spectrum. -/
def segalOriginalOrdinaryRankEquiv : (Q₀).stableHomotopyGroup 1 ≃+ ℤ :=
  AddEquiv.ofBijective ρ (segalOriginalOrdinaryRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy)

/-- Every ordinary cylinder class is its integral rank times the actual full affine-closing loop. -/
theorem segalOriginalOrdinary_eq_rank_zsmul (a : (Q₀).stableHomotopyGroup 1) :
    a = ρ a • stableTrace Q₀ L := by
  obtain ⟨x, rfl⟩ := (endomorphismComparison_stable_bijective f₀ 1).2 a
  have hr : ρ (stableHomotopyGroupMap cmp 1 x) = rc x := by
    change segalOriginalRank p E eP eS eE e₁ e₃
      (segalPositiveBoundary f₀ (stableHomotopyGroupMap cmp 1 x)) = _
    rw [← ConcreteCategory.comp_apply,
      ConcreteCategory.congr_hom (endomorphismComparison_positiveBoundary f₀)]
    rfl
  have ht : stableHomotopyGroupMap cmp 1 t₀ = stableTrace Q₀ L := by
    rw [segalOriginalStableTraceClass_eq_replacement p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy]
    exact segalRankOneUniversalReplacementTrace p E eP eS eE e₁ e₃ y cy
  calc
    stableHomotopyGroupMap cmp 1 x = stableHomotopyGroupMap cmp 1 (rc x • t₀) := congrArg (stableHomotopyGroupMap cmp 1)
      (segalOriginalStableTrace_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
        eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy x)
    _ = _ := by rw [map_zsmul, ht, hr]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
