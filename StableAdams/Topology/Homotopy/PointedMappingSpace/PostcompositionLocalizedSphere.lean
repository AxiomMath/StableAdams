module

import all StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere
import all StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.HomotopyGroup
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
import Batteries.Tactic.OpenPrivate
import StableAdams.Topology.Homotopy.PointedMappingSpace.LocalizationUnitRestriction

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open TauCeti

noncomputable section
open scoped Topology.Homotopy
namespace StableAdams.SectionedFibrationClassification.CBar
open private comp_bij from StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "a" => rpt (singularLocalTwoSphere p) (m+1)

theorem originalMayPositiveMappingPost_bijective_at {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (z : Z) (g : C(Z,Z')) (hz : IsSLocalHigh (SP p) z) (hg : IsSLocalHigh (SP p) (g z))
    (j : ℕ) [NeZero j] (f : MapStar.{1} a z)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (2*(m+1)+j)) g (x := z) rfl)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (postStar.{1} a z g) (x := f) rfl) := by
  let r := originalMayPositiveMappingRestriction p m z
  let s := originalMayPositiveMappingRestriction p m (g z)
  let F := postStar.{1} a z g
  let P := postStar.{1} (ULift.up.{1} (StableAdams.AlgebraicPermutativeCategories.spherePole (2*m+1+1))) z g
  have sq : s.comp F = P.comp r := by
    ext b : 1
    exact mapStar_ext fun _ => rfl
  have hb := (positiveMayEuclideanMapping_post_bijective_at (2*m+1) z g j (r f) h).comp
    ((originalMayPositiveMappingRestriction_weak p m z hz).2.2 j f)
  have hh := (comp_bij j _ _ _ r P f).mpr hb
  have hsF := (congrArg (fun k : C(MapStar.{1} a z, _) => Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) k (x := f) rfl)) sq).mpr hh
  have hs := (originalMayPositiveMappingRestriction_weak p m (g z) hg).2.2 j (F f)
  exact (hs.of_comp_iff' _).mp ((comp_bij j _ _ _ F s f).mp hsF)

open private ordinarySphere from StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.HomotopyGroup
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped TensorProduct

end StableAdams.SectionedFibrationClassification.CBar
