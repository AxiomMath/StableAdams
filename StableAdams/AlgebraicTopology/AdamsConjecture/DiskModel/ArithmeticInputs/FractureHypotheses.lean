module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.PositiveGrade
public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.HomologyFinitelyGenerated
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.AllGrades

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
# The single-factor hypothesis and finite integral homology of the realized May model

The singleton integral finite-generation theorem
`StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.finite_singH_fGL` is exactly
`MatrixFactorFin` (`matrixFactorFin`). With it:

* `fin_glMayU_final`: every `glMayU S` has finitely generated integral homology (endpoint 3).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- **The single-factor finite-generation theorem** (`finite_singH_fGL`) discharges `MatrixFactorFin`. -/
theorem matrixFactorFin : MatrixFactorFin := StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.finite_singH_fGL

section Grade

variable {n : ℕ} (I : Vec n)

/-- **Endpoint 3**: finite integral homology of `glMayU S`, for every `n`, `I`, `S` and `k`. -/
theorem fin_glMayU_final (S : RS n) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (glMayU (I := I) S))) k) :=
  fin_glMayU I matrixFactorFin S k

end Grade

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
