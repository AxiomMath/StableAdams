module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.Hom
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.CyclicLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original stable comparison and its base obstruction

The actual positive closed-loop class parametrizes the cylinder together with
its base cokernel. The full trace criteria retain the original fixed vertex.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma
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
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
local notation "CylD" => parallelCylinder (𝟙 D.nabla) (GammaSpace.nablaMap g)
local notation "fg" => GammaSpace.nablaMap g

variable (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "Hs" => segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y g h hh
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y g h hh cy
local notation "A" => D.nabla.stableHomotopyGroup 1 ⧸ (stableDifference D.nabla fg 1).range
local notation "b" => fixedPositiveBoundary D.nabla fg
local notation "j" => cylinderCokernelInclusion D.nabla fg 1

/-- The literal original positive-loop class combined with the actual Adams-difference cokernel. -/
def segalRankOneCylinderLift : A × ℤ →+ (CylD).stableHomotopyGroup 1 :=
  cylinderCyclicLift D.nabla fg t₀
local notation "L" => segalRankOneCylinderLift p E eP eS eE e₁ e₃ y g h hh cy

/-- The original parametrization adds the actual base class and the positive stable-trace multiple. -/
theorem segalRankOneCylinderLift_apply (a : A) (n : ℤ) : L (a,n) = j a + n • t₀ := rfl

section Winding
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
local notation "wy" => segalRankOneOriginalWindingEquiv p E eP eS eE e₁ e₃
  eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y

local notation "hw" => segalRankOneStableTraceHom_winding p E eP eS eE e₁ e₃ y g h hh cy
  eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- The full original stable trace is surjective exactly when its actual positive class generates the cylinder. -/
theorem segalRankOneStableTraceHom_surjective_iff :
    Function.Surjective Hs ↔ Function.Surjective (fun n : ℤ => n • t₀) := by
  constructor
  · intro hs t
    obtain ⟨l, hl⟩ := hs (Multiplicative.ofAdd t)
    refine ⟨(wy l).toAdd, ?_⟩
    exact (hw l).symm.trans (congrArg Multiplicative.toAdd hl)
  · intro hs t
    obtain ⟨n, hn⟩ := hs (Multiplicative.toAdd t)
    refine ⟨(wy).symm (Multiplicative.ofAdd n), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [hw, MulEquiv.apply_symm_apply]
    exact hn

end Winding

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
