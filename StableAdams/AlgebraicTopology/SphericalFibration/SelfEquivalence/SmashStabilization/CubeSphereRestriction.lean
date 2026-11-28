module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.MappingSpaceMap
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.Topology.Homotopy.GenLoop.Map
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionFibration
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
import StableAdams.Topology.Homotopy.PointedMappingSpace.LocalizationUnitRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.EvenPicardSpectrum.MayRectification
open TauCeti

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "z" => rpt X (m+1)
local notation "D" => 2*m+2

private theorem precomp_homeo_weak {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (e : A ≃ₜ B) {a : A} {b : B} (h : e a = b) (y : Z) :
    IsCubicalWeakEquivalence (precompStar.{1} (e : C(A,B)) h y) := by
  subst b
  exact isCubicalWeakEquivalence_homeomorph (precompStarHomeomorph.{1} e a y)

theorem originalMayPositiveCubeUnit_precomp_weak {Z : Type*} [TopologicalSpace Z]
    (y : Z) (hy : IsSLocalHigh (SP p) y) :
    IsCubicalWeakEquivalence (precompStar.{1} (originalMayPositiveCubeUnitMap p m).val
      (originalMayPositiveCubeUnitMap p m).property y) := by
  let e := cubeSphereEuclidean (2*m+1)
  let r := originalMayPositiveMappingRestriction p m y
  let c := precompStar.{1} (⟨e, e.continuous⟩ : C(CubeSphere D, TopCat.sphere.{1} D)) (cubeSphereEuclidean_base (2*m+1)) y
  have hc := precomp_homeo_weak e (cubeSphereEuclidean_base (2*m+1)) y
  have he : (precompStar.{1} (originalMayPositiveCubeUnitMap p m).val
      (originalMayPositiveCubeUnitMap p m).property y) = c.comp r := by
    apply ContinuousMap.ext
    intro f
    apply mapStar_ext
    intro t
    induction t using Quot.ind with | mk t => rfl
  rw [he]
  exact hc.comp (originalMayPositiveMappingRestriction_weak p m y hy)

theorem originalMayPositiveSM_cubeRestriction_bijective (f : SM X (m+1)) (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (originalMayPositiveSM_cubeRestriction p m) (x := f) rfl) := by
  have hz : IsSLocalHigh (SP p) z := by
    rw [← original_strict_sphere_positive_map_mark p m]
    intro s hs n
    let g := originalJStrictSpherePositiveMap p m
    let e := MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n+2)) g rfl)
      ((original_strict_sphere_positive_map_weak p m).2.2 (n+2) (lsBase (SP p) _))
    exact bijective_zpow_of_mulEquiv e.symm s (StrictLocalization.isSLocalHigh_LS (SP p) _ s hs n)
  let : CompactSpace (CubeSphere D) := Quot.compactSpace
  let e := mapStarHomeomorph'.{1} (sphereBase D) z
  let u := originalMayPositiveCubeUnitMap p m
  let r := precompStar.{1} u.val u.property z
  let i := hAutToMapStar z
  have eqn : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1)) (originalMayPositiveSM_cubeRestriction p m) (x := f) rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1)) (⟨e, e.continuous⟩ : C(MapStar.{1} (sphereBase D) z, PtMap.{1} (sphereBase D) z)) (x := r (i f)) rfl ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (x := i f) rfl ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i (x := f) rfl := by
    funext a
    induction a using Quotient.inductionOn with | h P => rfl
  rw [eqn]
  exact ((isCubicalWeakEquivalence_homeomorph e).2.2 _ _).comp
    (((originalMayPositiveCubeUnit_precomp_weak p m z hz).2.2 _ _).comp (sm_mapStar_homotopyGroup_bijective X (m+1) j f))

private theorem good_comp {T U V : Type*} [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace V]
    (j : ℕ) (g : C(U,V)) (f : C(T,U)) (t : T) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (g.comp f) (x := t) rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g (x := f t) rfl ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (x := t) rfl := by
  funext a
  induction a using Quotient.inductionOn with | h P => rfl

theorem originalMayPositiveTensorOne_bijective_iff_mappingFamily (f : SM X (m+1)) (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (StableAdams.EvenPicardSpectrum.selfEqTensorOneHom X (m+1)).toContinuousMap (x := f) rfl) ↔
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (originalMayPositiveSmashMappingFamily p m D) (x := originalMayPositiveSM_cubeRestriction p m f) rfl) := by
  let F := (StableAdams.EvenPicardSpectrum.selfEqTensorOneHom X (m+1)).toContinuousMap
  let G := originalMayPositiveSmashMappingFamily p m D
  let c := originalMayPositiveSM_cubeRestriction p m
  let c' := originalMayPositiveSM_cubeRestriction p (m+1)
  have sq : c'.comp F = G.comp c := ContinuousMap.ext fun t => (originalMayPositiveSmashMappingFamily_square p m t).symm
  let good (g : C(SM X (m+1), PtMap.{1} (sphereBase (D+2)) (rpt X ((m+1)+1)))) :=
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1)) g (x := f) rfl)
  have H : good (c'.comp F) ↔ good (G.comp c) := by rw [sq]
  dsimp only [good] at H
  rw [good_comp, good_comp,
    Function.Bijective.of_comp_iff' (originalMayPositiveSM_cubeRestriction_bijective p (m+1) (F f) j) _,
    Function.Bijective.of_comp_iff _ (originalMayPositiveSM_cubeRestriction_bijective p m f j)] at H
  exact H

end StableAdams.SectionedFibrationClassification.CBar
