module

public import StableAdams.Topology.Homotopy.Suspension.LowerPoleContraction
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {G : Type u} [TopologicalSpace G]

def suspReverse : Susp G → Susp G :=
  Quotient.map (fun x : G × unitInterval ↦ (x.1, unitInterval.symm x.2)) (by
    rintro x y (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · right; right
      simp only [h1, h2, unitInterval.symm_zero, and_self]
    · right; left
      simp only [h1, h2, unitInterval.symm_one, and_self])

omit [TopologicalSpace G] in
theorem suspReverse_mk (x : G × unitInterval) :
    suspReverse (Susp.mk G x) = Susp.mk G (x.1, unitInterval.symm x.2) := rfl

theorem continuous_suspReverse : Continuous (suspReverse (G := G)) := by
  apply (Susp.isQuotientMap_mk G).continuous_iff.mpr
  exact (Susp.continuous_mk G).comp (continuous_fst.prodMk
    (unitInterval.symmHomeomorph.continuous.comp continuous_snd))

theorem suspReverse_involutive : Function.Involutive (suspReverse (G := G)) := by
  intro x
  obtain ⟨y, rfl⟩ := Susp.mk_surjective G x
  simp only [suspReverse_mk, unitInterval.symm_symm]

omit [TopologicalSpace G] in
theorem suspHeight_reverse (x : Susp G) :
    suspHeight (suspReverse x) = unitInterval.symm (suspHeight x) :=
  Quotient.inductionOn x (fun _ ↦ rfl)

def upperToLower (x : upperPoleNeighborhood (G := G)) : lowerPoleNeighborhood (G := G) :=
  ⟨suspReverse x.val, by
    change (suspHeight (suspReverse x.val) : ℝ) < 1
    rw [suspHeight_reverse, unitInterval.coe_symm_eq]
    exact sub_lt_self 1 x.property⟩

def lowerToUpper (x : lowerPoleNeighborhood (G := G)) : upperPoleNeighborhood (G := G) :=
  ⟨suspReverse x.val, by
    change 0 < (suspHeight (suspReverse x.val) : ℝ)
    rw [suspHeight_reverse, unitInterval.coe_symm_eq]
    exact sub_pos.mpr x.property⟩

def upperLowerHomeomorph :
    (upperPoleNeighborhood (G := G)) ≃ₜ (lowerPoleNeighborhood (G := G)) where
  toFun := upperToLower
  invFun := lowerToUpper
  left_inv x := Subtype.ext (suspReverse_involutive x.val)
  right_inv x := Subtype.ext (suspReverse_involutive x.val)
  continuous_toFun := (continuous_suspReverse.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_suspReverse.comp continuous_subtype_val).subtype_mk _

variable [One G]

def upperPole : upperPoleNeighborhood (G := G) := upperLowerHomeomorph.symm lowerPole

def upperPoleContraction : ContinuousMap.Homotopy
    (ContinuousMap.id (upperPoleNeighborhood (G := G)))
    (ContinuousMap.const _ (upperPole (G := G))) where
  toFun x := upperLowerHomeomorph.symm
    (lowerPoleContraction (x.1, upperLowerHomeomorph x.2))
  continuous_toFun := upperLowerHomeomorph.symm.continuous.comp
    (lowerPoleContraction.continuous.comp
      (continuous_fst.prodMk (upperLowerHomeomorph.continuous.comp continuous_snd)))
  map_zero_left x := by
    change upperLowerHomeomorph.symm
      (lowerPoleContraction.toFun (0, upperLowerHomeomorph x)) = x
    rw [lowerPoleContraction.map_zero_left]
    exact upperLowerHomeomorph.symm_apply_apply x
  map_one_left x := by
    change upperLowerHomeomorph.symm
      (lowerPoleContraction.toFun (1, upperLowerHomeomorph x)) = upperPole
    rw [lowerPoleContraction.map_one_left]
    rfl

theorem contractible_upperPoleNeighborhood : ContractibleSpace (upperPoleNeighborhood (G := G)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨upperPole, ⟨upperPoleContraction⟩⟩

end StableAdams.SuspendedPowerMapDegree
