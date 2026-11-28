module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.LoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinderFundamentalGroup
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Ω-component rank and the fundamental-group comparison of κ

After the sequential replacement unit, κ lands in the rank-one component of the Ω-representative.
Its fundamental-group map, read through the replacement trace, is the degree-one roof of the
archived ordinary stable map: both send the positively oriented closing loop to the original
derived generator. Arbitrary topological closing paths are kept at the realized vertex only.
Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Topology
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SuspensionSpectrumHomEquiv StableAdams.MappingTorusLoopClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum
open RankOneFractureZero DerivedKappa ClosedMappingTorus SegalInterval SequentialTrace

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap f₀
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "D₀" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj Xp
local notation "d" => endomorphismDerivedStableEquiv f₀ 1
local notation "κ" => kappa p E eP eS eE e₁ e₃
local notation "M" => segalOriginalOrdinaryCompare p E eP eS eE e₁ e₃

/-- κ followed by the actual level-zero replacement unit of the derived coequalizer. -/
def kappaQ := (Spectrum.realMap (D₀).qUnitHom 0).f.comp κ

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))

local notation "H" => segalOriginalOrdinaryStableHom p E eP eS eE e₁ e₃ y

variable (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃) ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve

variable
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

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
