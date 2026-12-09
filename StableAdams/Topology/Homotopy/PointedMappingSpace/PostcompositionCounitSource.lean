module

import all StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpace
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceWeakEquivalence
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

@[expose] public section

open CategoryTheory MonoidalClosed Topology Simplicial
open StableAdams.GammaSpaceHomotopyTheory TauCeti
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.SectionedFibrationClassification.PointedSingularMapping StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private comp_bij from StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere

private abbrev P (A : PtCGWH.{0}) {Z B : PtCGWH.{0}} (g : Z ⟶ B) :=
  PtCGWH.Hom.toFun ((ihom A).map g)

theorem nativeMayCounitDomainPost_bijective_at (W : PtCGWH.{0}) [T2Space W] [CWComplex (Set.univ : Set W)]
    {Z B : PtCGWH.{0}} (g : Z ⟶ B) (j : ℕ)
    (h : ∀ f, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (P W g) (x := f) rfl)) :
    ∀ f, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (P (realObj (sing W)) g) (x := f) rfl) := by
  let r := PtCGWH.Hom.toFun (counitPrecomp W Z)
  let s := PtCGWH.Hom.toFun (counitPrecomp W B)
  let F := P W g
  let G := P (realObj (sing W)) g
  have sq : s.comp F = G.comp r := by
    ext f : 1
    exact PtCGWH.mapStar_hom_ext fun _ => rfl
  intro f
  obtain ⟨x,hx⟩ := (counitPrecomp_weak W Z).1 f
  apply (ContinuousMap.bijective_map_iff_of_path (N := Fin j) G hx.somePath).mp
  have h1 := (comp_bij j _ _ _ F s x).mpr (((counitPrecomp_weak W B).2.2 j (F x)).comp (h x))
  have h2 := (congrArg (fun k : C(_,_) => Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) k (x := x) rfl)) sq).mp h1
  exact (Function.Bijective.of_comp_iff _ ((counitPrecomp_weak W Z).2.2 j x)).mp ((comp_bij j _ _ _ r G x).mp h2)

private theorem basedPost_test {A Z B : Type*} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace B]
    (a : A) (z : Z) (b : B) (g : C(Z,B)) (hg : g z = b)
    (F : C(MapStar.{0} a z, MapStar.{0} a b))
    (hF : ∀ f x, (WithGeneratedByTopology.equiv (F f)).1 x = g ((WithGeneratedByTopology.equiv f).1 x))
    (j : ℕ) (f : MapStar.{0} a z) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := f) rfl) ↔
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (postStar.{0} a z g) (x := f) rfl) := by
  subst b
  have e : F = postStar.{0} a z g := ContinuousMap.ext fun t => mapStar_ext (hF t)
  rw [e]

theorem nativeMayCounitDomainPost_of_postStar (W : PtCGWH.{0}) [T2Space W] [CWComplex (Set.univ : Set W)]
    {Z B : PtCGWH.{0}} (g : Z ⟶ B) (j : ℕ)
    (h : ∀ f, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j)
      (postStar.{0} W.pt Z.pt (PtCGWH.Hom.toFun g)) (x := f) rfl)) :
    ∀ f, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (P (realObj (sing W)) g) (x := f) rfl) := by
  apply nativeMayCounitDomainPost_bijective_at W g j
  intro f
  exact (basedPost_test W.pt Z.pt B.pt (PtCGWH.Hom.toFun g) (PtCGWH.map_pt' g) (P W g)
    (fun _ _ => rfl) j f).mpr (h f)

end StableAdams.EvenPicardSpectrum.MayRectification
