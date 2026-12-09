module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.GroupCompletion
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Connectivity
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableComponentHom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components and integral rank of the original Adams cylinder

The original component homomorphism generates the ordered stable group.
Its Adams coinvariants are the literal cylinder group, whose integral rank
is the unique extension of the original rank along the base inclusion.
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
set_option quotPrecheck false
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

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "C₀" => parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀)
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "d₀" => stableDifference R₀ (GammaSpace.nablaMap f₀) 0
local notation "ib" => (stableHomotopyGroupMap (base (𝟙 R₀) (GammaSpace.nablaMap f₀)) 0).hom
local notation "hB" => segalOriginalZero_isSpecial p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
local notation "ce" => segalOriginalCylinderCokernelEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- The additive component map into the original ordered stable degree-zero group. -/
def segalOriginalStableComponentHom :
    Additive (lev (srcSp B₀ hB) 1).π₀ →+ (R₀).stableHomotopyGroup 0 :=
  segalStableComponentHom B₀ hB

local notation "ch" => segalOriginalStableComponentHom p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- Integral rank on the whole original degree-zero cylinder, without killing its reduced summand. -/
def segalOriginalCylinderZeroRank : (C₀).stableHomotopyGroup 0 →+ ℤ := by
  have hd : (d₀).range ≤ (r₀).ker := by
    rintro _ ⟨a, rfl⟩
    change r₀ (a - stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0 a) = 0
    have hr := DFunLike.congr_fun (segalOriginalRank_adams p E eP eS eE e₁ e₃) a
    change r₀ (stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0 a) = r₀ a at hr
    rw [map_sub, hr, sub_self]
  exact (QuotientAddGroup.lift (d₀).range r₀ hd).comp (ce).symm.toAddMonoidHom

local notation "cr" => segalOriginalCylinderZeroRank p E eP eS₁ eS eS₃ e₁ eE e₃ v
  eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- Cylinder rank on a literal base representative is precisely its original integral rank. -/
theorem segalOriginalCylinderZeroRank_base (a : (R₀).stableHomotopyGroup 0) :
    cr (ib a) = r₀ a := by
  unfold segalOriginalCylinderZeroRank
  simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  rw [← segalOriginalCylinderCokernelEquiv_mk p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT,
    AddEquiv.symm_apply_apply]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
