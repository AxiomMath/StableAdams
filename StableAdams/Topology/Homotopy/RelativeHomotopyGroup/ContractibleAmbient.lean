module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.PathFiber
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration

@[expose] public section

open CategoryTheory TauCeti StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval Topology Topology.Homotopy

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

private def fiberToPointHomeomorph (A : Type*) [TopologicalSpace A] :
    pathFiber (ContinuousMap.const A ()) () ≃ₜ A where
  toFun z := z.val.1
  invFun a := ⟨(a, ContinuousMap.const I ()), rfl, rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

theorem boundary_bijective_of_contractible_ambient (P : BasedTopPair)
    [ContractibleSpace P.pair.fst] (j : ℕ) :
    Function.Bijective (RelHomotopyGroup.boundary (N := Fin j) (X := P)) := by
  let incl := P.pair.map.hom
  let collapse := ContinuousMap.const P.pair.fst ()
  let forget : C(pathFiber incl (incl P.basepoint), P.pair.snd) :=
    ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  have square : (ContinuousMap.const P.pair.snd ()).comp (ContinuousMap.id _) =
      collapse.comp incl := rfl
  have weak : IsCubicalWeakEquivalence forget :=
    (isCubicalWeakEquivalence_homeomorph (fiberToPointHomeomorph P.pair.snd)).comp
      (isCubicalWeakEquivalence_pathFiberMap (ContinuousMap.id _) collapse square
        (isCubicalWeakEquivalence_id _) (isCubicalWeakEquivalence_toUnit_of_contractible _) (incl P.basepoint))
  let e := relativePathFiberEquiv P (Fin j)
  let base := pathFiberBase incl (x₀ := P.basepoint) rfl
  have eqn : RelHomotopyGroup.boundary (N := Fin j) (X := P) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forget (x := base) rfl ∘ e := by
    funext z
    obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective z
    exact (relativePathFiberEquiv_mk_projection P (Fin j) p).symm
  rw [eqn]
  exact (weak.2.2 j base).comp e.bijective

end StableAdams.PLocalPicardGroup.HomotopyExcision
