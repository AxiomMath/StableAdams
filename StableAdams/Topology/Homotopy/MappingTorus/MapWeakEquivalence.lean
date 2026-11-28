module

import all StableAdams.Topology.Homotopy.MappingTorus.Conjugation
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.WeakEquivalenceGluing
import Batteries.Tactic.OpenPrivate
import StableAdams.Topology.Homotopy.MappingTorus.EndpointPushout
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation

@[expose] public section

open StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR
noncomputable section
universe u v
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open private conjugateTorus from StableAdams.Topology.Homotopy.MappingTorus.Conjugation

private theorem sameUniverse {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y)) (h : ∀ x, i (f x) = g (i x))
    (hi : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map f g i h) := by
  have hwE : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φAmap (cylMap i) (cylMap_end i)) :=
    isWeak_of_homeo_square (eEnd X).symm (eEnd Y).symm
      (φ := i.prodMap (ContinuousMap.id _)) (fun _ => rfl)
      (isWeak_prodMap hi StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
  have w := isWeak_pushMap (endpointAttach f) (endpointAttach g) i (cylMap i) (cylMap_end i)
    (endpointAttach_comm f g i h) isClosed_endSet isClosed_endSet hi hwE
    (isWeak_prodMap hi StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id) isClosedHEP_endSet isClosedHEP_endSet
  apply isWeak_of_homeo_square (endpointPushoutHomeo f).symm (endpointPushoutHomeo g).symm _ w
  intro x
  apply (endpointPushoutHomeo g).injective
  simp only [Homeomorph.apply_symm_apply,endpointPushoutHomeo_naturality]

theorem isWeak_map_of_vertex {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y)) (h : ∀ x, i (f x) = g (i x))
    (hi : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map f g i h) := by
  let a : ULift.{v} X ≃ₜ X := Homeomorph.ulift
  let b : ULift.{u} Y ≃ₜ Y := Homeomorph.ulift
  let F := (a.symm : C(X, ULift.{v} X)).comp (f.comp (a : C(ULift.{v} X,X)))
  let G := (b.symm : C(Y, ULift.{u} Y)).comp (g.comp (b : C(ULift.{u} Y,Y)))
  let j := (b.symm : C(Y, ULift.{u} Y)).comp (i.comp (a : C(ULift.{v} X,X)))
  have hj (x) : j (F x) = G (j x) := congrArg ULift.up (h x.down)
  have w := sameUniverse F G j hj ((isWeak_of_homeomorph b.symm).comp (hi.comp (isWeak_of_homeomorph a)))
  apply isWeak_of_homeo_square (conjugateTorus F f a (fun _ => rfl))
    (conjugateTorus G g b (fun _ => rfl)) _ w
  intro z
  induction z using Quot.ind with | mk z => cases z <;> rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
