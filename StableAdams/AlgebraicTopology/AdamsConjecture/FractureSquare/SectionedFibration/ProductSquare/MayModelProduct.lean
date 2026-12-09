module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ComparisonZigzag
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

/-!
# The realized singleton product on the realized May model

For a grade `I`, a rigid subset `U` and a family `s : Fin k → 𝐧`:

* `mayProd`: the realized `∏_r d_{s_r}` on `glMayU` (`mayProjU`);
* `glMayToGUR`: for a nonzero grade `I`, `glMayToGU` typed into the section of the actual
  `glDiskRigidSections (singularAnalyticRealization 𝟭)`.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ} (I : Vec n) (U : RS n) {k : ℕ} (s : Fin k → Fin n)

/-- The realized `∏_r d_{s_r}` on the realized May model `glMayU`. -/
abbrev mayProd : glMayU (I := I) U ⟶ sprodU fun r =>
    glMayU (I := MonoidGamma.push (FinPt.proj n (s r)) I) (imageRS (FinPt.proj n (s r)) I U) :=
  sprodLiftU fun r => mayProjU I U (s r)

set_option maxHeartbeats 0 in
/-- `glMayToGU`, typed into the section of the actual `glDiskRigidSections (singularAnalyticRealization 𝟭)`. -/
abbrev glMayToGUR (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    glMayU (I := I) U ⟶ ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj U :=
  glMayToGU U hc

end StableAdams.ArithmeticFractureSquare.FdCoord
