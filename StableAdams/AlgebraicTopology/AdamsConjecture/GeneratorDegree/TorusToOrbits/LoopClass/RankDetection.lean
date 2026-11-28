module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral detection of the full original stable trace

The actual cylinder rank recovers winding on every original loop. It provides
an explicit left inverse for the forward stable trace when its Γ-rank triangle
commutes. The original identity span supplies this triangle concretely.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval SegalIntegralGrading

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
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
  (j : D ⟶ integerGamma.{1})
  (hj : h ≫ j = segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "Hs" => segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y g h hh
local notation "R" => segalRankOneCylinderRank g j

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
local notation "wy" => segalRankOneOriginalWindingEquiv p E eP eS eE e₁ e₃
  eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT cy hj

/-- Cylinder rank of every actual original stable trace is its integral winding. -/
theorem segalRankOneStableTraceHom_rank
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    R (Multiplicative.toAdd (Hs l)) = (wy l).toAdd := by
  rw [segalRankOneStableTraceHom_winding p E eP eS eE e₁ e₃ y g h hh cy
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT,
    map_zsmul, segalRankOneCylinderRank_one p E eP eS eE e₁ e₃ y g h hh cy j hj]
  simp only [zsmul_eq_mul, mul_one, Int.cast_id]

/-- Winding inverse after actual cylinder rank is a left inverse of the full trace. -/
theorem segalRankOneStableTraceHom_rank_leftInverse :
    Function.LeftInverse
      (fun t => (wy).symm (Multiplicative.ofAdd (R (Multiplicative.toAdd t)))) Hs := by
  intro l
  change (wy).symm (Multiplicative.ofAdd (R (Multiplicative.toAdd (Hs l)))) = l
  rw [segalRankOneStableTraceHom_rank p E eP eS eE e₁ e₃ y g h hh cy j hj
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT]
  exact (wy).symm_apply_apply l

/-- The full original forward stable trace is injective under its exact Γ-rank triangle. -/
theorem segalRankOneStableTraceHom_injective_of_rank : Function.Injective Hs :=
  (segalRankOneStableTraceHom_rank_leftInverse p E eP eS eE e₁ e₃ y g h hh cy j hj
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).injective

omit hj j h hh g D in
/-- For the original Adams identity span, actual cylinder rank of the whole trace equals winding. -/
theorem segalOriginalStableTraceHom_rank
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    segalRankOneCylinderRank f₀ (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
        (Multiplicative.toAdd
          (segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) l)) =
      (wy l).toAdd :=
  segalRankOneStableTraceHom_rank p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
    (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
    (segalOriginalIdentityRankTriangle p E eP eS eE e₁ e₃)
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT l

omit hj j h hh g D in
/-- The actual original unquotiented stable trace is injective, with no assumed rank interface. -/
theorem segalOriginalStableTraceHom_injective :
    Function.Injective (segalRankOneStableTraceHom p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp)) :=
  segalRankOneStableTraceHom_injective_of_rank p E eP eS eE e₁ e₃ y f₀ (𝟙 _) (by simp) cy
    (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
    (segalOriginalIdentityRankTriangle p E eP eS eE e₁ e₃)
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
