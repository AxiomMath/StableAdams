module

public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.Homotopy.Suspension.OpenEquatorHomotopyEquiv
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.ContractibleAmbient
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.ContractibleSubspace
import StableAdams.Topology.Homotopy.Excision.SuspensionPoleCover
import StableAdams.Topology.Homotopy.Suspension.UpperPoleContraction
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SuspendedPowerMapDegree StableAdams.ArithmeticFractureSquare.SuspensionSmash TauCeti
open StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {Y : Type*} [TopologicalSpace Y] (c : openEquator (G := Y)) (j : ℕ)

private noncomputable def upperBoundaryEquiv :=
  letI : One Y := ⟨openEquatorHomotopyEquiv.toFun c⟩
  Equiv.ofBijective _ (@boundary_bijective_of_contractible_ambient
    (srcPair upperPoleNeighborhood lowerPoleNeighborhood c) (contractible_upperPoleNeighborhood (G := Y)) j)

private noncomputable def lowerRelativeEquiv :=
  letI : One Y := ⟨openEquatorHomotopyEquiv.toFun c⟩
  Equiv.ofBijective _ (@ofHomotopyGroup_bijective_of_contractible_subspace
    (tgtPair upperPoleNeighborhood lowerPoleNeighborhood c) (contractible_lowerPoleNeighborhood (G := Y)) j)

/-- Suspension in the pole-cover long exact sequence coordinates. -/
noncomputable def poleCoverSuspension :
    HomotopyGroup (Fin j) Y (openEquatorHomotopyEquiv.toFun c) →
      HomotopyGroup (Fin (j+1)) (Susp Y) c.val :=
  (HomotopyGroup.congrEquiv (finSuccEquiv j)).symm ∘ (lowerRelativeEquiv c j).symm ∘
    RelHomotopyGroup.map (inclHom upperPoleNeighborhood lowerPoleNeighborhood c) ∘
    (upperBoundaryEquiv c j).symm ∘
      (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j).symm

theorem freudenthal_suspension_bijective [PathConnectedSpace Y] {n : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ 2*n-2)
    (connected : ∀ (y : Y) i, i < n → Subsingleton (HomotopyGroup (Fin i) Y y)) :
    Function.Bijective (poleCoverSuspension c j) :=
  (HomotopyGroup.congrEquiv (finSuccEquiv j)).symm.bijective.comp
    ((lowerRelativeEquiv c j).symm.bijective.comp
      ((suspensionCover_excision_bijective c hn hj connected).comp
        ((upperBoundaryEquiv c j).symm.bijective.comp
          (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j).symm.bijective)))

/-- Identify the absolute suspension class by a filling in the upper pole pair. -/
theorem poleCoverSuspension_of_filling
    (u : RelHomotopyGroup (Fin j) (srcPair upperPoleNeighborhood lowerPoleNeighborhood c))
    (v : HomotopyGroup (Option (Fin j)) (Susp Y) c.val)
    (h : RelHomotopyGroup.ofHomotopyGroup (X := tgtPair upperPoleNeighborhood lowerPoleNeighborhood c) v =
      RelHomotopyGroup.map (inclHom upperPoleNeighborhood lowerPoleNeighborhood c) u) :
    poleCoverSuspension c j
      (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j (RelHomotopyGroup.boundary u)) =
        (HomotopyGroup.congrEquiv (finSuccEquiv j)).symm v := by
  apply congrArg (HomotopyGroup.congrEquiv (finSuccEquiv j)).symm
  apply (lowerRelativeEquiv c j).symm_apply_eq.mpr
  refine Eq.trans (congrArg (RelHomotopyGroup.map (inclHom upperPoleNeighborhood lowerPoleNeighborhood c)) ?_) h.symm
  apply (upperBoundaryEquiv c j).symm_apply_eq.mpr
  exact (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j).symm_apply_apply _

open scoped unitInterval Topology.Homotopy

variable (p : RelGenLoop (Fin j) (srcPair upperPoleNeighborhood lowerPoleNeighborhood c))

private abbrev includedCube := RelGenLoop.map (inclHom upperPoleNeighborhood lowerPoleNeighborhood c) p

variable (G : (RelGenLoop.boundary (includedCube c j p)).val.HomotopyRel
    GenLoop.const.val (Cube.boundary (Fin j)))

end StableAdams.PLocalPicardGroup.HomotopyExcision
