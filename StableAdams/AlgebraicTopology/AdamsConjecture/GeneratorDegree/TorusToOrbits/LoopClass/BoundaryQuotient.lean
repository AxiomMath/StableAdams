module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.FundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryHom
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DifferenceCokernel
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Original Adams torus in the actual boundary quotient

The original forward torus trace descends modulo the actual cylinder base image.
Its full image and kernel are determined by the literal forward vertex, without
vanishing or rank normalization.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
open scoped Topology.Homotopy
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
variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "fg" => GammaSpace.nablaMap g
local notation "CylD" => parallelCylinder (𝟙 D.nabla) fg
local notation "Qh" => compareStableHom p E eP eS eE e₁ e₃ y
local notation "Hb" => segalRankOneBoundaryHom p E eP eS eE e₁ e₃ y g h hh

/-- The actual compatible forward spectrum-cylinder comparison. -/
def segalRankOneSpectrumCylinder :
    parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀) ⟶ CylD :=
  comparisonCylinder (GammaSpace.nablaMap f₀) fg (GammaSpace.nablaMap h) (by
    have hm := congrArg (fun m => nablaFunctor.map m) hh
    rw [Functor.map_comp, Functor.map_comp] at hm
    change GammaSpace.nablaMap f₀ ≫ GammaSpace.nablaMap h =
      GammaSpace.nablaMap h ≫ fg at hm
    exact hm)

local notation "δ" => segalRankOneSpectrumCylinder p E eP eS eE e₁ e₃ g h hh

/-- The original forward trace modulo the actual degree-one base image. -/
def segalRankOneBoundaryQuotientHom :
    FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy) →*
      Multiplicative ((CylD).stableHomotopyGroup 1 ⧸
        (stableHomotopyGroupMap (base (𝟙 D.nabla) fg) 1).hom.range) :=
  ((QuotientAddGroup.mk' (stableHomotopyGroupMap (base (𝟙 D.nabla) fg) 1).hom.range).comp
    (stableHomotopyGroupMap δ 1).hom).toMultiplicative.comp Qh

local notation "Hq" => segalRankOneBoundaryQuotientHom p E eP eS eE e₁ e₃ y g h hh

/-- The actual quotient boundary recovers the entire original forward boundary map. -/
theorem segalRankOneBoundaryQuotientHom_boundary
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    (boundaryBaseQuotientEquiv D.nabla fg (Multiplicative.toAdd (Hq l)) :
      D.nabla.stableHomotopyGroup 0) = Multiplicative.toAdd (Hb l) := by
  rw [segalRankOneBoundaryHom_forward]
  exact ConcreteCategory.congr_hom
    (positiveBoundary_natural (GammaSpace.nablaMap f₀) fg
      (GammaSpace.nablaMap h) (by
        have hm := congrArg (fun m => nablaFunctor.map m) hh
        rw [Functor.map_comp, Functor.map_comp] at hm
        change GammaSpace.nablaMap f₀ ≫ GammaSpace.nablaMap h =
          GammaSpace.nablaMap h ≫ fg at hm
        exact hm)) (Multiplicative.toAdd (Qh l))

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
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT cy

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
