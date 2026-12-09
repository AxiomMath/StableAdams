module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.Localization
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.WellPointed
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive analytic power in the actual PU sphere model

The analytic sphere has finite integral homology, pointed CW type and simple
connectivity. These allow the natural comparison from strict localization
to the actual PU construction.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.SimplicialSpaceRealization StableAdams.ConnectiveComplexKTheory
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

private def analyticPositiveSphereULinearHE (m : ℕ) :
    ContinuousMap.HomotopyEquiv (analyticPositiveSphereUPt m).carrier (ULift.{1} (CS (Fin (m + 1)))) :=
  Homeomorph.ulift.toHomotopyEquiv.trans
    ((analyticSpherePositiveLinearHE m).trans Homeomorph.ulift.symm.toHomotopyEquiv)

/-- The lifted actual analytic sphere is simply connected. -/
theorem analyticPositiveSphereUPt_simplyConnected (m : ℕ) :
    SimplyConnectedSpace (analyticPositiveSphereUPt m).carrier := by
  have : SimplyConnectedSpace (CS (Fin (m + 1))) := DiskSphere.sc_onePoint (m + 1) (by omega)
  have : SimplyConnectedSpace (ULift.{1} (CS (Fin (m + 1)))) :=
    (Homeomorph.ulift.{1, 0} (X := CS (Fin (m + 1)))).toHomotopyEquiv.simplyConnectedSpace
  exact (analyticPositiveSphereULinearHE m).simplyConnectedSpace

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.PointNerve
