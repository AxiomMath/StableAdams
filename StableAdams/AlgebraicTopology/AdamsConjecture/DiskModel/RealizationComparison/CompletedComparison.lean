module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.SectionMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The uncollapsed May→top comparison of `(𝒟, GL)`

`glPM n I S` is the composite `glPsi n I S ≫ glMayToTop n I S`, from the sections of
`mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels` to the topological sections `WtopGL`.
-/

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-! ### The uncollapsed `GL` comparison -/

/-- The uncollapsed May→top comparison of `(𝒟, GL)`. -/
abbrev glPM (n : ℕ) (I : Vec n) (S : RS n) :
    ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).obj S ⟶ (WtopGL n I).obj S :=
  glPsi n I S ≫ glMayToTop n I S

variable (p : ℕ) [Fact p.Prime]

variable (eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

end StableAdams.ArithmeticFractureSquare.Coherent
