module

public import StableAdams.Topology.Category.CGWH.Smash.Sphere
public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionFibration
import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
import StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.EvenPicardSpectrum.MayRectification
open TauCeti

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']

private theorem comp_bij (j : ℕ) (U V W : Type*) [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    (k : C(U,V)) (l : C(V,W)) (b : U) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (l.comp k) (x := b) rfl) ↔
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) l (x := k b) rfl ∘
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map k (x := b) rfl) := by
  apply Iff.of_eq
  apply congrArg Function.Bijective
  exact funext fun t => (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply l rfl k rfl t).symm

private theorem bijective_of_chart {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (j : ℕ) [NeZero j]
    (c : A ≃ₜ C) (d : B ≃ₜ D) (F : C(A,B)) (P : C(C,D))
    (sq : (d : C(_,_)).comp F = P.comp (c : C(_,_))) (x : A)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) P (x := c x) rfl)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := x) rfl) := by
  have hc := (homeoHomotopyGroupMulEquiv (Fin j) c (x := x) rfl).bijective
  have hd := (homeoHomotopyGroupMulEquiv (Fin j) d (x := F x) rfl).bijective
  have hh := (comp_bij j _ _ _ c P x).mpr (h.comp hc)
  rw [← sq] at hh
  exact (hd.of_comp_iff' _).mp ((comp_bij j A B D F (d : C(B,D)) x).mp hh)

private theorem post_chart {A : Type*} [TopologicalSpace A] (n : ℕ)
    (e : CubeSphere (n+1) ≃ₜ A) (a : A) (ha : e (sphereBase (n+1)) = a)
    (z : Z) (z' : Z') (g : C(Z,Z')) (hg : g z = z')
    (F : C(MapStar.{1} a z, MapStar.{1} a z'))
    (hF : ∀ f x, (WithGeneratedByTopology.equiv (F f)).1 x = g ((WithGeneratedByTopology.equiv f).1 x))
    (j : ℕ) [NeZero j] (f : MapStar.{1} a z)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin ((n+1)+j)) g hg)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := f) rfl) := by
  subst a
  let : CompactSpace (CubeSphere (n+1)) := Quot.compactSpace
  let c := (precompStarHomeomorph.{1} e (sphereBase (n+1)) z).trans (mapStarHomeomorph'.{1} _ z)
  let d := (precompStarHomeomorph.{1} e (sphereBase (n+1)) z').trans (mapStarHomeomorph'.{1} _ z')
  let P := ptPost.{1} (n+1) z z' g hg
  have sq : (d : C(_,_)).comp F = P.comp (c : C(_,_)) := by
    ext b : 1
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact hF b (e x)
  exact bijective_of_chart j c d F P sq f (sphereMappingPost_bijective_at.{1} (n+1) z z' g hg j (c f) h)

theorem positiveMayEuclideanMapping_post_bijective_at (n : ℕ) (z : Z) (g : C(Z,Z'))
    (j : ℕ) [NeZero j] (f : MapStar.{1} (ULift.up.{1} (StableAdams.AlgebraicPermutativeCategories.spherePole (n+1))) z)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin ((n+1)+j)) g (x := z) rfl)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (postStar.{1} _ z g) (x := f) rfl) :=
  post_chart n (cubeSphereEuclidean n) _ (cubeSphereEuclidean_base n) z (g z) g rfl _
    (postStar_apply _ z g) j f h

end StableAdams.SectionedFibrationClassification.CBar
