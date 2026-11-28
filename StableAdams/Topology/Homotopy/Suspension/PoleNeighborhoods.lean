module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Set StableAdams.ArithmeticFractureSquare.SuspensionSmash

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {G G' : Type u}

def lowerPoleNeighborhood : Set (Susp G) := {x | (suspHeight x : ℝ) < 1}

def upperPoleNeighborhood : Set (Susp G) := {x | 0 < (suspHeight x : ℝ)}

theorem isOpen_lowerPoleNeighborhood [TopologicalSpace G] :
    IsOpen (lowerPoleNeighborhood (G := G)) :=
  isOpen_lt (continuous_subtype_val.comp continuous_suspHeight) continuous_const

theorem isOpen_upperPoleNeighborhood [TopologicalSpace G] :
    IsOpen (upperPoleNeighborhood (G := G)) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_suspHeight)

theorem poleNeighborhoods_cover :
    lowerPoleNeighborhood (G := G) ∪ upperPoleNeighborhood = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  change (suspHeight x : ℝ) < 1 ∨ 0 < (suspHeight x : ℝ)
  by_cases h : (suspHeight x : ℝ) < 1
  · exact Or.inl h
  · right
    linarith

theorem suspHeight_suspLabelMap (f : G → G') (x : Susp G) :
    suspHeight (suspLabelMap f x) = suspHeight x := by
  exact Quotient.inductionOn x (fun _ ↦ rfl)

theorem suspLabelMap_lower_preimage (f : G → G') :
    suspLabelMap f ⁻¹' lowerPoleNeighborhood = lowerPoleNeighborhood := by
  ext x
  simp only [mem_preimage, lowerPoleNeighborhood, mem_ofPred_eq, suspHeight_suspLabelMap]

theorem suspLabelMap_upper_preimage (f : G → G') :
    suspLabelMap f ⁻¹' upperPoleNeighborhood = upperPoleNeighborhood := by
  ext x
  simp only [mem_preimage, upperPoleNeighborhood, mem_ofPred_eq, suspHeight_suspLabelMap]

end StableAdams.SuspendedPowerMapDegree
