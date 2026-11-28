module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSource
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RigidNerveProper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe-`1` analytic source comparison without the geometric premise

`isEquiv_anToRealU` (the source comparison `anToRealU` of the analytic-source identification of the
paper's `κ`) takes `RigGeom`; it is `rigGeom_SN` (`isCGWH_nSN`, `isProper_nSN`). Hence
`isEquiv_anToRealU_SN`: `anToRealU` is an equivalence of Γ-spaces with rigid sections.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (e0 : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (𝟭 SSet.{0}))) (eT : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

theorem isEquiv_anToRealU_SN : RigSObj.IsEquiv (anToRealU e0 eT) :=
  isEquiv_anToRealU e0 eT rigGeom_SN

end StableAdams.ArithmeticFractureSquare.PointNerve
