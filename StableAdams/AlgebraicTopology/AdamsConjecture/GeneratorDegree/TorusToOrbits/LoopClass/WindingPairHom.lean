module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.MappedLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderNaturality
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgeBoundaryPair
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.ForwardEdge
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual paired winding homomorphism

The original torus fundamental group maps through the literal spectral cylinder
and forward enriched edge to a pair whose image and kernel are computed in winding coordinates.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.OrderedStableSuspension
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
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
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)

variable (x y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cx : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ι" => incl p E eP eS eE e₁ e₃
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y

variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
local notation "ag" => realizedEnd (toSSet.map ((GammaSpace.nablaMap g).f 0))
local notation "target" => segalRankOneForwardTargetClosing p E eP eS eE e₁ e₃ g h hh k e
local notation "δ" => GammaSpace.nablaMap (gammaCylinderMap h h (by simp) hh)
local notation "cmp" => endomorphismComparison f₀
local notation "vDx" => vertexStable D.nabla
  (((GammaSpace.nablaMap h).f 0).app (op ⦋0⦌) ((ι).app (op ⦋0⦌) x))
include hh

omit eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT in
/-- The actual torus group map, ordered trace, forward cylinder and joint edge observation. -/
def segalRankOneWindingPairHom :
    FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy) →*
      Multiplicative (C.nabla.stableHomotopyGroup 1 × D.nabla.stableHomotopyGroup 0) :=
  ((segalEdgeBoundaryPair g k e).comp
    ((stableHomotopyGroupMap δ 1).hom.comp (stableHomotopyGroupMap cmp 1).hom)).toMultiplicative.comp
      (mappedTraceHom a₀ (parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀))
        (compare p E eP eS eE e₁ e₃) zy)

local notation "H" => segalRankOneWindingPairHom p E eP eS eE e₁ e₃ y g h hh k e
local notation "V" => (stableTrace C.nabla (target x cx), vDx)

include cy

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
