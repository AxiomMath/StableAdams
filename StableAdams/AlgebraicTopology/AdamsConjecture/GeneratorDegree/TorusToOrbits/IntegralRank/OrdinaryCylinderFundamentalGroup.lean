module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fundamental groups of the actual ordinary Γ-cylinder comparison

The original torus maps into the sequential replacement of the ordinary
Γ-cylinder. Its fundamental-group map is bijective and its integral boundary
coordinate is literal collapse winding. Both replacement units and the whole
ordinary comparison map are retained. No derived Γ-cylinder is involved.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.FreeSequentialSpectra StableAdams.MappingTorusLoopClass StableAdams.HomotopyCoequalizerBoundary StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.SectionedFibrationClassification.BFGamma
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval SequentialTrace

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "Q₀" => GammaSpace.nabla (gammaCylinder (𝟙 B₀) f₀)
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "cmp" => endomorphismComparison f₀

/-- The actual original torus map followed by the ordinary Γ-cylinder comparison. -/
def segalOriginalOrdinaryCompare :
    C(Torus a₀, |toSSet.obj ((Q₀).E 0)|) :=
  (realizedSpectrumMap cmp).comp (compare p E eP eS eE e₁ e₃)

local notation "M" => segalOriginalOrdinaryCompare p E eP eS eE e₁ e₃

/-- The actual ordinary comparison followed by its own sequential replacement unit. -/
def segalOriginalOrdinaryCompareQ :
    C(Torus a₀, |toSSet.obj ((Q₀).qSpectrum.E 0)|) :=
  (realMap (Q₀).qUnitHom 0).f.comp M

local notation "MQ" => segalOriginalOrdinaryCompareQ p E eP eS eE e₁ e₃

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "vy" => ClosedMappingTorus.vertex a₀ zy
local notation "FQ" => FundamentalGroup.map MQ vy

/-- The ordinary replacement fundamental-group map in unreplaced ordered stable coordinates. -/
def segalOriginalOrdinaryStableHom :
    FundamentalGroup (Torus a₀) vy →* Multiplicative ((Q₀).stableHomotopyGroup 1) :=
  (replacementTraceEquiv Q₀ (M vy)).toMonoidHom.comp FQ

local notation "H" => segalOriginalOrdinaryStableHom p E eP eS eE e₁ e₃ y

variable
  (eS₁ eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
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
  (hzR : RigSObj.IsEquiv
    (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "w" => segalRankOneOriginalWindingEquiv p E eP eS eE e₁ e₃
  eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
