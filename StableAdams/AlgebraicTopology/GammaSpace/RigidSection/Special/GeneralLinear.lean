module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.Equivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Special.FiberSegal
import StableAdams.AlgebraicTopology.GammaSpace.May.Special
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset
open StableAdams.ArithmeticFractureSquare.ModP.Et

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.GammaSpaceHomotopyTheory

noncomputable section
namespace StableAdams.RigidSectionFiberSegal

abbrev glMay : RigSObj.{0} :=
  mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels

def glMay_vertex (n : ℕ) (I : Vec n) : glMay.G.fiber n I _⦋0⦌ := by
  letI := isIso_glPsi n I (fullRS n)
  exact (glMay.X.emb n I (fullRS n)).app _
    ((inv (glPsi n I (fullRS n))).app _ (glVtx n I (fullRS n)))

theorem glMay_segalWeak : SegalWeak glMay :=
  fun n I => fiberSegal_weak _ (maySingGamma_isSpecial _) n I (glMay_vertex n I)

end StableAdams.RigidSectionFiberSegal
