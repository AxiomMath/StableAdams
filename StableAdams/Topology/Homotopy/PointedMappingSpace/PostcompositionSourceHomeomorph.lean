module

import all StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere
public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
import Batteries.Tactic.OpenPrivate
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration

@[expose] public section

open Topology
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u v
open private comp_bij from StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionEuclideanSphere
private abbrev CO {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] (a : A) (z : Z) :=
  {f : C(A,Z) // f a = z}

private def forget {A : Type u} {Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [T2Space A]
    [IsGeneratedBy tests.{u} A] (a : A) (z : Z) : C(MapStar.{u} a z, CO a z) :=
  ⟨fun f => WithGeneratedByTopology.equiv (mapStarHomeomorph a z f),
    WithGeneratedByTopology.continuous_equiv.comp (mapStarHomeomorph a z).continuous⟩

private def test {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] (j : ℕ) (f : C(A,Z)) :=
  ∀ a, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) f (x := a) rfl)

private theorem forget_test {A : Type u} {Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [T2Space A]
    [IsGeneratedBy tests.{u} A] (a : A) (z : Z) (j : ℕ) : test j (forget a z) := by
  intro b
  let e := mapStarHomeomorph a z
  have he := (isCubicalWeakEquivalence_homeomorph e).2.2 j b
  have eqn : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (forget a z) (x := b) rfl =
      homotopyGroupKifyEquiv j (e b) ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (⟨e,e.continuous⟩ : C(_, _)) (x := b) rfl := by
    funext c
    induction c using Quotient.inductionOn with | h f => rfl
  rw [eqn]
  exact (homotopyGroupKifyEquiv j (e b)).bijective.comp he

private theorem square_test {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (j : ℕ) (r : C(A,C)) (s : C(B,D)) (F : C(A,B)) (G : C(C,D))
    (sq : s.comp F = G.comp r) (hr : test j r) (hs : test j s) (sur : Function.Surjective r) :
    test j F ↔ test j G := by
  have atMark (x : A) : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := x) rfl) ↔
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) G (x := r x) rfl) := by
      exact ((hs (F x)).of_comp_iff' _).symm.trans (((comp_bij j A B D F s x).symm).trans
        (((congrArg (fun k : C(A,D) => Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) k (x := x) rfl)) sq).to_iff).trans
          ((comp_bij j A C D r G x).trans (Function.Bijective.of_comp_iff _ (hr x)))))
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := sur y
    exact (atMark x).mp (h x)
  · exact fun h x => (atMark x).mpr (h _)

private def coPost {A Z Z' : Type*} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace Z']
    (a : A) (z : Z) (g : C(Z,Z')) : C(CO a z, CO a (g z)) :=
  ⟨fun f => ⟨g.comp f.1, congrArg g f.2⟩,
    ((ContinuousMap.continuous_postcomp g).comp continuous_subtype_val).subtype_mk _⟩

private theorem coPost_iff {A : Type u} {Z Z' : Type*} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace Z']
    [T2Space A] [IsGeneratedBy tests.{u} A] (a : A) (z : Z) (g : C(Z,Z')) (j : ℕ) :
    test j (postStar.{u} a z g) ↔ test j (coPost a z g) :=
  square_test j (forget a z) (forget a (g z)) _ _ rfl (forget_test _ _ _) (forget_test _ _ _)
    (WithGeneratedByTopology.equiv.surjective.comp (mapStarHomeomorph a z).surjective)

private def coChart {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    (e : A ≃ₜ B) (a : A) (z : Z) : CO a z ≃ₜ CO (e a) z :=
  (Homeomorph.arrowCongr e (Homeomorph.refl Z)).subtype fun f => by
    change f a = z ↔ f (e.symm (e a)) = z
    rw [e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
theorem nativeMaySmallSourcePost_bijective_at {A : Type u} {B : Type v} {Z Z' : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace Z']
    [T2Space A] [T2Space B] [IsGeneratedBy tests.{u} A] [IsGeneratedBy tests.{v} B]
    (e : A ≃ₜ B) (a : A) (z : Z) (g : C(Z,Z')) (j : ℕ) :
    test j (postStar.{u} a z g) ↔ test j (postStar.{v} (e a) z g) := by
  let c := coChart e a z
  let d := coChart e a (g z)
  exact (coPost_iff a z g j).trans ((square_test j (c : C(CO a z, CO (e a) z)) (d : C(CO a (g z), CO (e a) (g z))) (coPost a z g) (coPost (e a) z g)
    rfl ((isCubicalWeakEquivalence_homeomorph c).2.2 j) ((isCubicalWeakEquivalence_homeomorph d).2.2 j)
    c.surjective).trans (coPost_iff (e a) z g j).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
