module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.SmashPowerIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedSmashFibration
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology StableAdams.ArithmeticFractureSquare.LocalizedSmashUnit
open StableAdams.ArithmeticFractureSquare.CWFlatSmash

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "A" => euclideanRankOneSphere

def originalMayPositiveSphereUnit : C(TopCat.sphere.{1} (2*(m+1)), RV X (m+1)) :=
  (originalJStrictSpherePositiveMap p m).comp
    (eta (SP p) (pointedSphere (2*(m+1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole _))))

def originalMaySphereUnitLeaf : C(TopCat.sphere.{1} 2, (RP X).X) :=
  (Classical.choose (exists_original_strict_sphere_counit_equiv p)).invFun.comp (eta (SP p) A)

private theorem flat_unit (y : TopCat.sphere.{1} (2*(m+1))) :
    fxFlatHomeo X m (originalMayPositiveSphereUnit p m y) =
      reflectedOriginalUnitSpherePower (SP p) (A).base
        (Classical.choose (exists_original_strict_sphere_counit_equiv p)) m y := by
  let B := RP X
  let K := toSSet.obj X
  let : T2Space B.X := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  let : CWComplex (Set.univ : Set B.X) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  let e := Classical.choose (exists_original_strict_sphere_counit_equiv p)
  have h := DFunLike.congr_fun (reflectedUnitBasedEquiv_comp_eta (SP p) (A).base B e m) y
  exact ((fxFlatHomeo X m).apply_symm_apply _).trans h

def originalMaySphereBlockIndex (n : ℕ) :
    (Σ _ : Fin (n+1), Fin 2) ≃ Fin (2*(n+1)) :=
  finSigmaFinEquiv.trans (finCongr (by simp; omega))

theorem originalMayPositiveSphereUnit_cube (y : Fin (2*(m+1)) → unitInterval) :
    fxFlatHomeo X m (originalMayPositiveSphereUnit p m
      (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere _ y))) =
      Flat.mk (fun j : Fin (m+1) => originalMaySphereUnitLeaf p
        (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
          (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk (fun _ : Fin (m+1) => 1) (originalMaySphereBlockIndex m) y j)))) := by
  exact (flat_unit p m _).trans (reflectedOriginalUnitSpherePower_cube_pole (SP p) _ m y)

end StableAdams.SectionedFibrationClassification.CBar
