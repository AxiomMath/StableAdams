module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.FixedClasses
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.WindingEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original forward stable trace

The literal positive closed interval determines the full stable trace before
quotienting by the actual cylinder base image.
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
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "CylD" => parallelCylinder (𝟙 D.nabla) (GammaSpace.nablaMap g)
local notation "δ" => segalRankOneSpectrumCylinder p E eP eS eE e₁ e₃ g h hh
local notation "Qh" => compareStableHom p E eP eS eE e₁ e₃ y
local notation "fg" => GammaSpace.nablaMap g
local notation "Hq" => segalRankOneBoundaryQuotientHom p E eP eS eE e₁ e₃ y g h hh

/-- The original realized comparison followed by the actual forward spectral cylinder map. -/
def segalRankOneStableTraceHom :
    FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy) →*
      Multiplicative ((CylD).stableHomotopyGroup 1) :=
  (stableHomotopyGroupMap δ 1).hom.toMultiplicative.comp Qh

local notation "Hs" => segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y g h hh
local notation "mk" => QuotientAddGroup.mk' (stableHomotopyGroupMap (base (𝟙 D.nabla) fg) 1).hom.range
local notation "Hf" => segalRankOneFixedBoundaryHom p E eP eS eE e₁ e₃ y g h hh

/-- The literal original quotient trace is the quotient of the actual forward stable trace. -/
theorem segalRankOneStableTraceHom_quotient
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    mk (Multiplicative.toAdd (Hs l)) = Multiplicative.toAdd (Hq l) := rfl

/-- The actual fixed positive boundary recovers the original fixed-boundary homomorphism. -/
theorem segalRankOneStableTraceHom_boundary
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    fixedPositiveBoundary D.nabla fg (Multiplicative.toAdd (Hs l)) =
      Multiplicative.toAdd (Hf l) := rfl

variable (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "vf" => segalRankOneFixedVertex p E eP eS eE e₁ e₃ y cy g h hh

/-- The actual forward stable class of the positive interval with its original affine closing path. -/
def segalRankOneStableTraceClass : (CylD).stableHomotopyGroup 1 :=
  Multiplicative.toAdd (Hs (FundamentalGroup.fromPath ⟦loop p E eP eS eE e₁ e₃ y cy⟧))

local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y g h hh cy

/-- The positive class is the actual spectral image of the original ordered realized loop trace. -/
theorem segalRankOneStableTraceClass_loop :
    t₀ = stableHomotopyGroupMap δ 1
      (stableTrace (parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀))
        ((loop p E eP eS eE e₁ e₃ y cy).map (compare p E eP eS eE e₁ e₃).continuous)) := by
  change stableHomotopyGroupMap δ 1 (Multiplicative.toAdd (Qh (FundamentalGroup.fromPath
    ⟦loop p E eP eS eE e₁ e₃ y cy⟧))) = _
  rw [compareStableHom_loop]
  rfl

/-- The actual positive stable class has the literal fixed vertex as its boundary. -/
theorem segalRankOneStableTraceClass_boundary : fixedPositiveBoundary D.nabla fg t₀ = vf :=
  segalRankOneFixedBoundaryHom_positiveLoop p E eP eS eE e₁ e₃
    (y := y) (cy := cy) (g := g) (h := h) (hh := hh)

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

/-- Before quotienting, every original forward stable trace is its winding multiple of the actual positive class. -/
theorem segalRankOneStableTraceHom_winding
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    Multiplicative.toAdd (Hs l) = (wy l).toAdd • t₀ := by
  obtain ⟨l⟩ := l
  induction l using Quotient.inductionOn with
  | h l =>
    have ht := segalRankOneMapped_winding_all_choices p E eP eS eE e₁ e₃
      eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
      hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y y cy cy
      (parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀))
      (compare p E eP eS eE e₁ e₃) l
    change stableHomotopyGroupMap δ 1 (Multiplicative.toAdd (Qh (FundamentalGroup.fromPath ⟦l⟧))) = _
    rw [compareStableHom_loop, segalRankOneStableTraceClass_loop]
    change stableHomotopyGroupMap δ 1 (stableTrace _ (l.map _)) = _
    rw [ht, map_zsmul]

end Winding

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
