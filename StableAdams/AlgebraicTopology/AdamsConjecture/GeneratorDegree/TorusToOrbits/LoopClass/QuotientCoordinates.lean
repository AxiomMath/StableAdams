module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryTransport
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exact original quotient coordinates

The closed original interval has the inverse-boundary class of its literal image
vertex. Every original quotient trace is its winding multiple, without rank normalization.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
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
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
local notation "fg" => GammaSpace.nablaMap g
local notation "CylD" => parallelCylinder (𝟙 D.nabla) fg
local notation "Hq" => segalRankOneBoundaryQuotientHom p E eP eS eE e₁ e₃ y g h hh
local notation "vDy" => vertexStable D.nabla
  (((GammaSpace.nablaMap h).f 0).app (op ⦋0⦌)
    ((incl p E eP eS eE e₁ e₃).app (op ⦋0⦌) y))

/-- The literal forward vertex with fixedness proved by the original closing simplex. -/
def segalRankOneFixedVertex : fixedStableZero D.nabla fg :=
  ⟨vDy, segalRankOneForwardImageVertex_fixed p E eP eS eE e₁ e₃ y cy g h hh⟩

local notation "vf" => segalRankOneFixedVertex p E eP eS eE e₁ e₃ y cy g h hh

/-- The actual quotient class whose boundary is the closed interval's literal vertex. -/
def segalRankOneQuotientVertex :
    (CylD).stableHomotopyGroup 1 ⧸ (stableHomotopyGroupMap (base (𝟙 D.nabla) fg) 1).hom.range :=
  (boundaryBaseQuotientEquiv D.nabla fg).symm vf

local notation "vq" => segalRankOneQuotientVertex p E eP eS eE e₁ e₃ y cy g h hh

/-- The actual quotient vertex has the literal fixed vertex as its boundary. -/
theorem segalRankOneQuotientVertex_boundary :
    boundaryBaseQuotientEquiv D.nabla fg vq = vf :=
  (boundaryBaseQuotientEquiv D.nabla fg).apply_symm_apply vf

/-- The original closed interval represents the actual inverse-boundary vertex class. -/
theorem segalRankOneBoundaryQuotientHom_positiveLoop :
    Multiplicative.toAdd (Hq (FundamentalGroup.fromPath
      ⟦loop p E eP eS eE e₁ e₃ y cy⟧)) = vq := by
  apply (boundaryBaseQuotientEquiv D.nabla fg).injective
  rw [segalRankOneQuotientVertex_boundary]
  apply Subtype.ext
  rw [segalRankOneBoundaryQuotientHom_boundary]
  exact segalRankOneBoundaryHom_positiveLoop p E eP eS eE e₁ e₃ y cy g h hh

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
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT cy

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
