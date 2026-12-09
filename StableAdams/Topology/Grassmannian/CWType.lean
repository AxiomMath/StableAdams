module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Grassmannian.CWType.NeighborhoodRetraction
import StableAdams.Topology.Grassmannian.CWType.Pointed
import StableAdams.Topology.CWComplex.HomotopyType.OpenNormedSpace
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology Matrix
open scoped Matrix.Norms.L2Operator
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.SequentialMappingCone.OpenNormedCW StableAdams.SequentialMappingCone.GrassmannianPointedCW
open StableAdams.SequentialMappingCone.GrassmannianNeighborhood

universe u

namespace StableAdams.SequentialMappingCone.GeometricGrassmannianCW

theorem grass_hasCWType (n N : ℕ) : HasCWType (Grass n N) :=
  retract_open_hasCWType (isOpen_neighborhood n N)
    (grassInclusion n N) (grassRetraction n N) (grassRetraction_inclusion n N)

theorem ginf_hasPointedCWType (n : ℕ) (P : Grass n n) :
    HasPointedCWType (Ginf n) (stgG n n P) :=
  grass_pointed_cw_type_of_unpointed_finite n P fun k => grass_hasCWType n (n + k)

def standardPlane (n : ℕ) : Grass n n := q ⟨1, by simp [Frame]⟩

theorem hasCWType_of_pointed {X : Type u} [TopologicalSpace X] {x : X}
    (h : HasPointedCWType X x) : HasCWType X := by
  obtain ⟨B, hB, hT2, hCW, b, ⟨e⟩⟩ := h
  let := hB
  let := hT2
  let := hCW
  let E : ContinuousMap.HomotopyEquiv X B :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := ⟨e.left.toHomotopy⟩
      right_inv := ⟨e.right.toHomotopy⟩ }
  exact ⟨B, inferInstance, inferInstance, univ, inferInstance,
    ⟨E.trans (Homeomorph.Set.univ B).symm.toHomotopyEquiv⟩⟩

theorem ginf_hasCWType (n : ℕ) : HasCWType (Ginf n) :=
  hasCWType_of_pointed (ginf_hasPointedCWType n (standardPlane n))

end StableAdams.SequentialMappingCone.GeometricGrassmannianCW
