module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.InsideSupport
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et

/-!
# The realized Segal projection

`projMay I U s` is the realized Segal projection `d_s` on the singular nerve of the realized rigid
action category `actDR I U`: the singular nerve map of `fdJ`, transported along `actJ_proj_eq`.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ} (I : Vec n) (U : RS n)

/-- The realized Segal projection `d_s` on the realized rigid section (`realFdS`, transported). -/
abbrev projMay (s : Fin n) : (actDR I U).actionCat.singNerve ⟶
    (actDR (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).actionCat.singNerve :=
  (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).singNerveMap ≫
    eqToHom (congrArg ContArrowCat.singNerve (actJ_proj_eq I U s))

variable {k : ℕ} (s : Fin k → Fin n)

end StableAdams.ArithmeticFractureSquare.FdCoord
