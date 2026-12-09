module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.MayModelProduct
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-!
# The realized May model and the retractions of `GL^{top}`

* `glMayGUR_rretr`, `glMayGUR_tgtRetr`: `glMayToGU`, typed into the sections of the actual `glDiskRigidSections (singularAnalyticRealization 𝟭)`,
  intertwines the realized lowering with the zero-section retraction `rretr` and the target retraction `tgtRetr`
  (`glMayToGU_lower`).
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ} (I : Vec n) (U : RS n)

set_option maxHeartbeats 0 in
/-- `glMayToGU` intertwines the realized lowering with the zero-section retraction `rretr` of the actual `glDiskRigidSections`. -/
theorem glMayGUR_rretr (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    glMayToGUR I U eT hc ≫ rretr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X I U =
      mayLowerU I U (zeroRS n) ≫ glMayToGUR I (zeroRS n) eT hc :=
  glMayToGU_lower I hc (zeroRS_le n U)

set_option maxHeartbeats 0 in
/-- `glMayToGU` intertwines the realized lowering with the target retraction `tgtRetr` of the actual `glDiskRigidSections`. -/
theorem glMayGUR_tgtRetr (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (s : Fin n)
    (hc' : ¬ MonoidGamma.push (FinPt.proj n s) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :
    glMayToGUR (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U) eT hc' ≫
        tgtRetr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X (FinPt.proj n s) I U =
      mayLowerU (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)
          (imageRS (FinPt.proj n s) I (zeroRS n)) ≫
        glMayToGUR (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I (zeroRS n)) eT hc' :=
  glMayToGU_lower (MonoidGamma.push (FinPt.proj n s) I) hc' (rigidImage_mono (zeroRS_le n U))

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {k : ℕ} (s : Fin k → Fin n)

end StableAdams.ArithmeticFractureSquare.FdCoord
