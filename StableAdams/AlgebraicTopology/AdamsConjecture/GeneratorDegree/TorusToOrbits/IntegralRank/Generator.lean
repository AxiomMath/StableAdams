module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DegreeOne
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.ZeroSectionClassification
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.RankDetection
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral classification of the original positive cylinder boundary

Every actual original cylinder class is the integral multiple of its positive
closed trace. The positive boundary is an isomorphism with the original base
stable degree-zero group, retaining the literal interval and its orientation.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.FreeSequentialSpectra StableAdams.MappingTorusLoopClass StableAdams.HomotopyCoequalizerBoundary StableAdams.SuspensionSpectrumHomEquiv
noncomputable section
set_option autoImplicit false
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
  (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "C₀" => parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀)
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "rc" => segalRankOneCylinderRank f₀ (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
local notation "Hs" => segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp)
local notation "bdry" => positiveBoundary R₀ (GammaSpace.nablaMap f₀)
local notation "v₀" => vertexStable R₀ (NatTrans.app (incl p E eP eS eE e₁ e₃) (op ⦋0⦌) y)
local notation "traceBij" => segalOriginalStableTraceHom_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

/-- Every literal cylinder class is its integral rank times the actual positive closed trace. -/
theorem segalOriginalStableTrace_eq_rank_zsmul (t : (C₀).stableHomotopyGroup 1) :
    t = rc t • t₀ := by
  obtain ⟨l, hl⟩ := (traceBij).2 (Multiplicative.ofAdd t)
  have ha : Multiplicative.toAdd (Hs l) = t := congrArg Multiplicative.toAdd hl
  rw [← ha, segalOriginalStableTraceHom_rank p E eP eS eE e₁ e₃ y cy
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT]
  exact segalRankOneStableTraceHom_winding p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT l

/-- Actual integral rank is bijective on the whole original stable degree-one cylinder group. -/
theorem segalOriginalCylinderOneRank_bijective : Function.Bijective rc := by
  constructor
  · intro a b hab
    rw [segalOriginalStableTrace_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy a,
      segalOriginalStableTrace_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy b, hab]
  · intro n
    refine ⟨n • t₀, ?_⟩
    rw [map_zsmul, segalRankOneCylinderRank_one p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
      (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
      (segalOriginalIdentityRankTriangle p E eP eS eE e₁ e₃)]
    simp only [zsmul_eq_mul, mul_one, Int.cast_id]

/-- The actual positive boundary sends every class to its integral multiple of the original vertex. -/
theorem segalOriginalPositiveBoundary_eq_rank_zsmul (t : (C₀).stableHomotopyGroup 1) :
    bdry t = rc t • v₀ := by
  calc
    bdry t = bdry (rc t • t₀) := congrArg bdry
      (segalOriginalStableTrace_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
        eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy t)
    _ = rc t • v₀ := by
      rw [map_zsmul]
      have hb := congrArg Subtype.val
        (segalRankOneStableTraceClass_boundary p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy)
      change bdry t₀ = vertexStable R₀
        (((GammaSpace.nablaMap (𝟙 B₀)).f 0).app (op ⦋0⦌)
          (NatTrans.app (incl p E eP eS eE e₁ e₃) (op ⦋0⦌) y)) at hb
      have hid : GammaSpace.nablaMap (𝟙 B₀) = 𝟙 R₀ := nablaFunctor.map_id B₀
      rw [hid] at hb
      change bdry t₀ = v₀ at hb
      exact congrArg (fun a => rc t • a) hb

/-- The literal oriented positive boundary is bijective, without a derived-model substitution. -/
theorem segalOriginalPositiveBoundary_bijective : Function.Bijective bdry := by
  have hr := segalOriginalRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  have hcoord (t : (C₀).stableHomotopyGroup 1) : r₀ (bdry t) = rc t := rfl
  constructor
  · intro a b hab
    apply (segalOriginalCylinderOneRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy).1
    exact (hcoord a).symm.trans ((congrArg r₀ hab).trans (hcoord b))
  · intro a
    obtain ⟨t, ht⟩ := (segalOriginalCylinderOneRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy).2 (r₀ a)
    exact ⟨t, hr.1 ((hcoord t).trans ht)⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
