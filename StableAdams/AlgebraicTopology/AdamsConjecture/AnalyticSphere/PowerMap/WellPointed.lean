module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AnalyticPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeProductHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed all-rank analytic sphere used in strict localization

The literal realized vertex maps to the collapsed fat wedge. The
suspension-smash collar therefore gives well-pointedness for this vertex.
-/

open CategoryTheory Opposite Topology StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The actual pointed analytic sphere in rank `m + 1`. -/
abbrev analyticSpherePositivePt (m : ℕ) : PtSp.{0} :=
  ⟨Qk (sphTop (m + 1)), snBlock.ptR (m + 1)⟩

/-- The existing analytic-to-linear comparison in all positive ranks. -/
def analyticSpherePositiveLinearHE (m : ℕ) :
    ContinuousMap.HomotopyEquiv (analyticSpherePositivePt m).carrier (CS (Fin (m + 1))) :=
  let z : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (snBlock.Xr (m + 1)) :=
    { toFun := (zPowRealEquiv m).toFun
      invFun := (zPowRealEquiv m).invFun
      left_inv := (zPowRealEquiv m).left_inv.map fun H => H.toHomotopy
      right_inv := (zPowRealEquiv m).right_inv.map fun H => H.toHomotopy }
  (z.symm.trans (tauHE m)).trans (xrToCS_he m)

end StableAdams.ArithmeticFractureSquare.PointNerve
