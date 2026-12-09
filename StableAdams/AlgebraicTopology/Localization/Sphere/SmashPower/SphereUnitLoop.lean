module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.SphereUnit
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.BottomClassCoordinate
import all Mathlib.AlgebraicTopology.Reedy.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Topology.Defs.Filter
import all TauCeti.Topology.Homotopy.GenLoop.Map
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
import StableAdams.Topology.Homotopy.PointedMappingSpace.LocalizationUnitRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology
open StableAdams.EvenPicardSpectrum.MayRectification
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev A := RV (singularLocalTwoSphere p) (m+1)
private abbrev a := rpt (singularLocalTwoSphere p) (m+1)
private abbrev dim (m : ℕ) := 2*m+2
private abbrev pole (m : ℕ) := ULift.up.{1} (StableAdams.AlgebraicPermutativeCategories.spherePole (dim m))

private theorem unit_base : originalMayPositiveSphereUnit p m (pole m) = a p m :=
  (congrArg (originalJStrictSpherePositiveMap p m) (eta_base (SP p) _)).trans
    (originalJStrictSpherePositiveEquiv p m).map_base

private def chart := cubeSphereEuclidean (2*m+1)
private def unitRep : PtMapSet (sphereBase (dim m)) (a p m) :=
  ⟨(originalMayPositiveSphereUnit p m).comp ⟨chart m, (chart m).continuous⟩, by
    change originalMayPositiveSphereUnit p m (chart m _) = _
    rw [show chart m (sphereBase (dim m)) = pole m from cubeSphereEuclidean_base _]
    exact unit_base p m⟩

def originalMayPositiveSphereUnitLoop : Ω^ (Fin (dim m)) (A p m) (a p m) :=
  sphereLoopEquiv _ _ (unitRep p m)

theorem originalMayPositiveSphereUnitLoop_apply (z : Cube (dim m)) :
    originalMayPositiveSphereUnitLoop p m z =
      originalMayPositiveSphereUnit p m (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere _ z)) := by
  apply congrArg (originalMayPositiveSphereUnit p m)
  apply congrArg ULift.up
  exact (StableAdams.AlgebraicPermutativeCategories.euclidean_cube_quotient (2*m+1)).choose_spec.1 z

private theorem actual_local : IsSLocalHigh (SP p) (a p m) := by
  rw [show a p m = _ from (original_strict_sphere_positive_map_mark p m).symm]
  intro s hs n
  let f := originalJStrictSpherePositiveMap p m
  let e := MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n+2)) f rfl)
    ((original_strict_sphere_positive_map_weak p m).2.2 (n+2) (lsBase (SP p) _))
  exact SphereDegreeGen.bijective_zpow_of_mulEquiv e.symm s (StrictLocalization.isSLocalHigh_LS (SP p) _ s hs n)

/-- Every bottom class is obtained by postcomposing the specified sphere unit with an endomorphism. -/
theorem originalMayPositiveSphereUnitLoop_generates
    (x : HomotopyGroup (Fin (dim m)) (A p m) (a p m)) :
    ∃ f : PtMapSet (a p m) (a p m), HomotopyGroup.map f.1 f.2 (hcls (originalMayPositiveSphereUnitLoop p m)) = x := by
  let z := a p m
  let r := originalMayPositiveMappingRestriction p m z
  let e := chart m
  have he : e (sphereBase (dim m)) = pole m := cubeSphereEuclidean_base _
  let back := precompStar.{1} (⟨e.symm, e.symm.continuous⟩ : C(_, _)) (e.symm_apply_eq.mpr he.symm) z
  let forward := precompStar.{1} (⟨e, e.continuous⟩ : C(_, _)) he z
  let : CompactSpace (CubeSphere (dim m)) := Quot.compactSpace
  let cubeE := SphereDegreeGen.mapStarHomeomorph'.{1} (sphereBase (dim m)) z
  let rvE := mapStarHomeomorph z z
  let equiv := sphereComponentsEquiv.{1} (dim m) z
  obtain ⟨b, hb⟩ := Quotient.exists_rep (equiv.symm x)
  obtain ⟨F, hF⟩ := (originalMayPositiveMappingRestriction_weak p m z (actual_local p m)).1 (back (cubeE.symm b))
  let f := WithGeneratedByTopology.equiv (rvE F)
  refine ⟨f, ?_⟩
  have h := (hF.map forward.continuous).map cubeE.continuous
  have hcancel : forward (back (cubeE.symm b)) = cubeE.symm b := by
    apply mapStar_ext
    intro t
    exact congrArg (fun v => (WithGeneratedByTopology.equiv (cubeE.symm b)).1 v) (e.symm_apply_apply t)
  rw [hcancel, Homeomorph.apply_symm_apply] at h
  have hh := congrArg equiv (Quotient.sound (s := pathSetoid _) h)
  exact hh.trans ((congrArg equiv hb).trans (equiv.apply_symm_apply x))

/-- The specified generator may differ from the chosen coordinate by a p-local unit. -/
theorem originalMayPositiveSphereUnitLoop_degree_isUnit :
    IsUnit (originalMayPositivePiCoord p m (Additive.ofMul (hcls (originalMayPositiveSphereUnitLoop p m)))) := by
  let c := originalMayPositivePiCoord p m
  obtain ⟨f, hf⟩ := originalMayPositiveSphereUnitLoop_generates p m (c.symm 1).toMul
  have hx := originalMayPositivePiCoord_map p m f (Additive.ofMul (hcls (originalMayPositiveSphereUnitLoop p m)))
  have he : c (LocalizedSphereDegree.piEnd f (Additive.ofMul (hcls (originalMayPositiveSphereUnitLoop p m)))) = 1 :=
    (congrArg (fun x => c (Additive.ofMul x)) hf).trans (c.apply_symm_apply 1)
  exact ⟨⟨_, _, hx.symm.trans he, (mul_comm _ _).trans (hx.symm.trans he)⟩, rfl⟩

theorem originalMayPositiveSphereUnitLoop_ne_one : hcls (originalMayPositiveSphereUnitLoop p m) ≠ 1 := by
  intro h
  have hu := originalMayPositiveSphereUnitLoop_degree_isUnit p m
  exact hu.ne_zero ((congrArg (fun y => originalMayPositivePiCoord p m (Additive.ofMul y)) h).trans
    (originalMayPositivePiCoord p m).map_zero)

end StableAdams.SectionedFibrationClassification.CBar
