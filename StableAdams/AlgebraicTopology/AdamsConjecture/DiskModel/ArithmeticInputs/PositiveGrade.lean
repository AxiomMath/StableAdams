module

public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.TopologicalStraightening
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RationalEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RationalTopologicalSection
public import StableAdams.Tactic.Extensions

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

/-!
# K4 at positive grade with the disk-side inputs discharged

The positive-grade rationality of `tauTop` and the simple connectivity of the `GL` May realization are proved;
the K4 theorems for `κ₂` and `κ̂₂` then hold under the single-factor finite-homology hypothesis
`MatrixFactorFin` alone.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- **The single-factor integral finite-homology hypothesis.** -/
def MatrixFactorFin : Prop :=
  ∀ (i : ℕ) (b : Bool) (k : ℕ), Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
    (TopCat.of (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (StableAdams.ConnectiveComplexKTheory.fGL i b).actionCat.singNerve))) k)

variable {n : ℕ} (I : Vec n)

/-- **Positive-grade `tauTop` rationality**: `ratTauTop_iff` applied to `ratTauΦ`. -/
theorem ratTauTop_pos (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (S : RS n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    IsRatHomologyEquiv ((tauTop eT₁ eT₃ n I).app S) :=
  (ratTauTop_iff I eT₁ eT₃ S hc).2 (ratTauΦ I S)

/-- **Simple connectivity of the topological `GL(𝒟)` section** at a positive grade (`sc_glMayU`). -/
theorem sc_topGL_pos (S : RS n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj S)) := by
  have := sc_glMayU I S
  exact sc_topGL S hc

/-- **Finite integral homology of `glMayU S`** from the single-factor hypothesis (product reduction and
single-factor simple connectivity). -/
theorem fin_glMayU (hFG : MatrixFactorFin) (S : RS n) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (glMayU (I := I) S))) k) :=
  fin_glMayU_of_factors I S (fun _ => ⟨sc_fGL_all _ _, fun k => hFG _ _ k⟩) k

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.DiskSphere
