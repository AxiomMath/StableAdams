module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.ReducedAdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Coinvariants
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.ZeroSectionClassification
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.ReducedDifference
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-zero classification of the literal original Adams cylinder

Integral rank on the original base kills its actual reduced component classes.
The base-surjective cylinder therefore has bijective degree-zero integral rank.
The unquotiented degree-one trace still retains its degree-one Adams difference.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalInterval SegalRankSplitting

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

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "sr" => segalOriginalReducedAdams p E eP eS eE e₁ e₃
local notation "dr" => AddMonoidHom.id (AddMonoidHom.ker r₀) - sr
local notation "ib" => AddCommGrpCat.Hom.hom (stableHomotopyGroupMap (base (𝟙 R₀) (GammaSpace.nablaMap f₀)) 0)
local notation "ch" => segalOriginalStableComponentHom p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
local notation "cr" => segalOriginalCylinderZeroRank p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
local notation "hr" => segalOriginalRank_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
local notation "hk" => segalOriginalRankKernel_subsingleton p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- The actual reduced Adams difference is bijective on the proved trivial rank kernel. -/
theorem segalOriginalReducedDifference_bijective : Function.Bijective dr := by
  let _ := hk
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The literal base inclusion is bijective in stable degree zero. -/
theorem segalOriginalCylinderBase_zero_bijective : Function.Bijective ib := by
  constructor
  · intro a b hab
    apply (hr).1
    have h := congrArg cr hab
    rw [segalOriginalCylinderZeroRank_base, segalOriginalCylinderZeroRank_base] at h
    exact h
  · exact segalOriginal_cylinder_base_surjective p E eP eS₁ eS eS₃ e₁ eE e₃ v
      eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))

variable (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
  ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
include y cy

/-- Only the literal degree-one Adams difference remains for full original trace bijectivity. -/
theorem segalOriginalStableTraceHom_bijective_iff_degreeOne :
    Function.Bijective (segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp)) ↔
      Function.Surjective (stableDifference R₀ (GammaSpace.nablaMap f₀) 1) := by
  have he := segalOriginalStableTraceHom_bijective_iff_reduced p E eP eS eE e₁ e₃ y cy
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  exact he.trans (and_iff_left (segalOriginalReducedDifference_bijective p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).1)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
