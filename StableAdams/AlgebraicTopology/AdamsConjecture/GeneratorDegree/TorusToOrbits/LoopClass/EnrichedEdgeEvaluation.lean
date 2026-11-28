module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.Hom
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Generator
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full original cylinder classes under an enriched edge

The actual edge extension and positive boundary evaluate every original
stable-degree-one class by its integral rank. The edge track retains the
original affine closure; no derived comparison or target vanishing is used.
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
open RankOneFractureZero ClosedMappingTorus SegalInterval SegalIntegralGrading SegalIntegerRank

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
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
local notation "τ" => replacementTrace R₀ (GammaSpace.nablaMap f₀)
  (NatTrans.app (inclQ p E eP eS eE e₁ e₃) (op ⦋0⦌) y)
  (RankOneFractureTrace.closingQ p E eP eS eE e₁ e₃ y cy)
local notation "v₀" => vertexStable R₀
  (NatTrans.app (incl p E eP eS eE e₁ e₃) (op ⦋0⦌) y)
local notation "bdry" => positiveBoundary R₀ (GammaSpace.nablaMap f₀)

/-- The original integral generator is the directly included replacement trace. -/
theorem segalOriginalStableTraceClass_eq_replacement : t₀ = τ := by
  apply (segalOriginalPositiveBoundary_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy).1
  have ht : bdry t₀ = v₀ := by
    rw [segalOriginalPositiveBoundary_eq_rank_zsmul p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy,
      segalRankOneCylinderRank_one p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
        (segalOriginalIntegerGrade p E eP eS eE e₁ e₃) (by simp), one_zsmul]
  have hτ : bdry τ = v₀ := by
    change (Positive.sIso R₀ 1).inv
      (stableHomotopyGroupMap (collapse (𝟙 R₀) (GammaSpace.nablaMap f₀)) 1 τ) = v₀
    rw [RankOneFractureTrace.replacementTrace_boundary]
    exact ConcreteCategory.congr_hom (Positive.sIso R₀ 1).hom_inv_id v₀
  exact ht.trans hτ.symm

variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))

variable (j : D ⟶ integerGamma.{1})
  (hj : h ≫ j = segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
include hj

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
