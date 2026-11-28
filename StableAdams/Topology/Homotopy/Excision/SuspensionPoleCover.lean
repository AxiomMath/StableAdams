module

public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
public import StableAdams.Topology.Homotopy.Suspension.OpenEquator
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.ContractibleCover
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.Suspension.OpenEquatorHomotopyEquiv
import StableAdams.Topology.Homotopy.Suspension.UpperPoleContraction
import TauCeti.Topology.Homotopy.HomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open Set StableAdams.SuspendedPowerMapDegree StableAdams.ArithmeticFractureSquare.SuspensionSmash TauCeti

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

/-- Excision for the actual open pole cover of the unreduced suspension.
The relative cubes indexed by `Fin j` have dimension `j + 1`. -/
theorem suspensionCover_excision_bijective {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (c : openEquator (G := Y)) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 2 * n - 2)
    (connected : ∀ (y : Y) i, i < n → Subsingleton (HomotopyGroup (Fin i) Y y)) :
    Function.Bijective (RelHomotopyGroup.map (N := Fin j)
      (inclHom upperPoleNeighborhood lowerPoleNeighborhood c)) := by
  letI : One Y := ⟨openEquatorHomotopyEquiv.toFun c⟩
  letI := contractible_upperPoleNeighborhood (G := Y)
  letI := contractible_lowerPoleNeighborhood (G := Y)
  let e := openEquatorHomotopyEquiv (G := Y)
  apply coneCover_excision_bijective _ _ c _ _ hn _ hj
  · rw [isOpen_upperPoleNeighborhood.interior_eq, isOpen_lowerPoleNeighborhood.interior_eq,
      union_comm, poleNeighborhoods_cover]
  · exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  · intro x i hi
    letI := connected (e.toFun x) i hi
    exact ((StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 i x).1.subsingleton

end StableAdams.PLocalPicardGroup.HomotopyExcision
