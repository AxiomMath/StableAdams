module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.BasedEquivOfHomeomorph
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.SmashPowerIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology StableAdams.ArithmeticFractureSquare.CWFlatSmash

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

local notation "A[" n "]" =>
  pointedSphere (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))

/-- The named positive-rank sphere map has a based homotopy inverse. Both
homotopies fix the chosen pole, as needed to transport based self-maps. -/
def originalJStrictSpherePositiveEquiv :
    BasedHomotopyEquiv (LS (SP p) (A[m])) (RV (singularLocalTwoSphere p) (m+1))
      (lsBase (SP p) (A[m])) (rpt (singularLocalTwoSphere p) (m+1)) := by
  let X := singularLocalTwoSphere p
  let B := RP X
  letI : T2Space B.X := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (toSSet.obj X)
  letI : CWComplex (Set.univ : Set B.X) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (toSSet.obj X)
  let e := LocalizedSmashUnit.reflectedUnitBasedEquiv (SP p) euclideanRankOneSphere.base B
    (Classical.choose (exists_original_strict_sphere_counit_equiv p)) m
  let h := (fxFlatHomeo X m).symm
  have hb : h (base B (m+1)) = rpt X (m+1) := by
    rw [← e.map_base]
    exact original_strict_sphere_positive_map_mark p m
  exact e.trans (CWFlatSmashSelfEquivalence.homeoBasedEquiv h hb)

theorem originalJStrictSpherePositiveEquiv_toFun :
    (originalJStrictSpherePositiveEquiv p m).toFun = originalJStrictSpherePositiveMap p m := rfl

end StableAdams.SectionedFibrationClassification.CBar
