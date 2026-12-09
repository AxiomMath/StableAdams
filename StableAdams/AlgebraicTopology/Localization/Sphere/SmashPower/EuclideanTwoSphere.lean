module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.HomologyIso
public import StableAdams.Topology.Category.CGWH.Smash.Sphere
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev spherePole₂ : TopCat.sphere.{1} 2 := ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)

/-- The Euclidean two-sphere with the pole used for strict localization. -/
abbrev euclideanRankOneSphere : PtSp.{1} := pointedSphere 2 spherePole₂

end StableAdams.SectionedFibrationClassification.CBar
