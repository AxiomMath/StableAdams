module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.HomologyIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology AlgebraicTopology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.PointedSphereSmashUnit

open TransportedSphereUnitHomology CWFlatSmashMaps

abbrev spherePS (d : ℕ) (a : TopCat.sphere.{u} d) : PSpace.{u} :=
  sourcePSpace (pointedSphere d a)

end StableAdams.ArithmeticFractureSquare.PointedSphereSmashUnit
