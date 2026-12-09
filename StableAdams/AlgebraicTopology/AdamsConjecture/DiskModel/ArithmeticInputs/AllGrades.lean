module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.PositiveGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.ZeroGrade
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RationalEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizationLadder

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKCompleteness
 StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

/-!
# The disk-side arithmetic inputs at every grade

`ratTauTop_all`, `sc_topGL_all`, `fin_topGL_all`: at every grade, given a vertex, the topological
`τ̃` (`tauTop`) is a rational homology equivalence on rigid sections, and the topological `GL(𝒟)`
section is simply connected with finitely generated integral homology (zero grade by the
collapse), the last from the single-factor hypothesis `MatrixFactorFin`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

section AllGrades

variable {n : ℕ} (I : Vec n)

/-- **`tauTop` is a rational homology equivalence at every grade** with a source vertex: the zero grade by
`rat_GU_zero` (both sides collapse), positive grades by `ratTauTop_pos`. -/
theorem ratTauTop_all (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (S : RS n)
    (x : (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌) :
    IsRatHomologyEquiv ((tauTop eT₁ eT₃ n I).app S) := by
  by_cases hc : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  · subst hc
    exact rat_GU_zero (WtopGL n _) rfl S (tauTop eT₁ eT₃ n _) x
  · exact ratTauTop_pos I eT₁ eT₃ S hc

/-- **Simple connectivity of the topological `GL(𝒟)` section at every grade** with a vertex. -/
theorem sc_topGL_all (S : RS n) (y : ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S) _⦋0⦌) :
    SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S)) := by
  by_cases hc : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  · subst hc
    exact sc_GU_zero (WtopGL n _) rfl S y
  · exact sc_topGL_pos I S hc

/-- **Finite integral homology of the topological `GL(𝒟)` section at every grade** with a vertex; positive grades
use the single-factor hypothesis `MatrixFactorFin`. -/
theorem fin_topGL_all (hFG : MatrixFactorFin) (S : RS n)
    (y : ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S) _⦋0⦌) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S))) k) := by
  by_cases hc : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  · subst hc
    exact fin_GU_zero (WtopGL n _) rfl S y k
  · exact fin_topGL S hc (fin_glMayU I hFG S) k

end AllGrades

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (hpq : p ≠ q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hαG : AlphaWeak p _ goodFactors_DGL) (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

end StableAdams.ArithmeticFractureSquare.DiskSphere
