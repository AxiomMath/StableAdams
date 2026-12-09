module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.HyperplaneSplit
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.ChordHomotopy
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Splitting a finite antipode fiber into singleton fibers

This file combines cut localization with cubical splitting.  A finite antipode
fiber is recursively separated by coordinate cuts.  The resulting factor list
is ordered with right-cut factors before left-cut factors, exactly as required
by `genLoopClass_eq_right_mul_left`.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace BigOperators
open Metric Set Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {N E : Type*} [DecidableEq N]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x : UnitSphere E}

/-- The homotopy class of a generalized loop, with the quotient packaged behind
its intended `HomotopyGroup` result type. -/
def homotopyClassOfGenLoop {M X : Type*} [TopologicalSpace X] {y : X}
    (p : Ω^ M X y) : HomotopyGroup M X y :=
  Quotient.mk' p

/-- `F` lists exactly the points at which `p` takes the antipodal value. -/
def IsAntipodeFiber (p : Ω^ N (UnitSphere E) x) (F : Finset (I^N)) : Prop :=
  ∀ t : I^N, t ∈ F ↔ p t = -x

/-! ## Choosing a separating cut -/

/-! ## The two coordinate embeddings -/

/-- Coordinate embedding used by the left restriction. -/
def leftCutPoint (i : N) (c : ℝ) (t : I^N) : I^N :=
  Function.update t i
    (Set.projIcc (0 : ℝ) 1 zero_le_one (c * (t i : ℝ)))

/-- Coordinate embedding used by the right restriction. -/
def rightCutPoint (i : N) (c : ℝ) (t : I^N) : I^N :=
  Function.update t i
    (Set.projIcc (0 : ℝ) 1 zero_le_one (c + (1 - c) * (t i : ℝ)))

@[simp]
theorem leftCutPoint_coord (i : N) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (t : I^N) : (leftCutPoint i c t i : ℝ) = c * (t i : ℝ) := by
  have ht0 : 0 ≤ (t i : ℝ) := unitInterval.nonneg (t i)
  have ht1 : (t i : ℝ) ≤ 1 := unitInterval.le_one (t i)
  have hz0 : 0 ≤ c * (t i : ℝ) := mul_nonneg hc0 ht0
  have hz1 : c * (t i : ℝ) ≤ 1 := by
    calc
      c * (t i : ℝ) ≤ 1 * 1 := mul_le_mul hc1 ht1 ht0 zero_le_one
      _ = 1 := one_mul 1
  rw [leftCutPoint, Function.update_self, Set.coe_projIcc,
    min_eq_right hz1, max_eq_right hz0]

@[simp]
theorem rightCutPoint_coord (i : N) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (t : I^N) :
    (rightCutPoint i c t i : ℝ) = c + (1 - c) * (t i : ℝ) := by
  have ht0 : 0 ≤ (t i : ℝ) := unitInterval.nonneg (t i)
  have ht1 : (t i : ℝ) ≤ 1 := unitInterval.le_one (t i)
  have hcoef : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hz0 : 0 ≤ c + (1 - c) * (t i : ℝ) :=
    add_nonneg hc0 (mul_nonneg hcoef ht0)
  have hmul : (1 - c) * (t i : ℝ) ≤ (1 - c) * 1 :=
    mul_le_mul_of_nonneg_left ht1 hcoef
  have hz1 : c + (1 - c) * (t i : ℝ) ≤ 1 := by
    linarith
  rw [rightCutPoint, Function.update_self, Set.coe_projIcc,
    min_eq_right hz1, max_eq_right hz0]

theorem leftCutPoint_coord_le (i : N) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (t : I^N) : (leftCutPoint i c t i : ℝ) ≤ c := by
  rw [leftCutPoint_coord i c hc0 hc1]
  have h := mul_nonneg hc0 (sub_nonneg.mpr (unitInterval.le_one (t i)))
  nlinarith

theorem rightCutPoint_coord_ge (i : N) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (t : I^N) : c ≤ (rightCutPoint i c t i : ℝ) := by
  rw [rightCutPoint_coord i c hc0 hc1]
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hc1) (unitInterval.nonneg (t i)))

theorem leftCutPoint_injective (i : N) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    Function.Injective (leftCutPoint i c) := by
  intro s t hst
  funext j
  by_cases hji : j = i
  · subst j
    apply Subtype.ext
    have h := congrArg (fun u : I^N => (u i : ℝ)) hst
    rw [leftCutPoint_coord i c hc0.le hc1.le,
      leftCutPoint_coord i c hc0.le hc1.le] at h
    exact mul_left_cancel₀ hc0.ne' h
  · simpa [leftCutPoint, Function.update_of_ne hji] using
      congrArg (fun u : I^N => u j) hst

theorem rightCutPoint_injective (i : N) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    Function.Injective (rightCutPoint i c) := by
  intro s t hst
  funext j
  by_cases hji : j = i
  · subst j
    apply Subtype.ext
    have h := congrArg (fun u : I^N => (u i : ℝ)) hst
    rw [rightCutPoint_coord i c hc0.le hc1.le,
      rightCutPoint_coord i c hc0.le hc1.le] at h
    have hcoef : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
    exact mul_left_cancel₀ hcoef (add_left_cancel h)
  · simpa [rightCutPoint, Function.update_of_ne hji] using
      congrArg (fun u : I^N => u j) hst

/-! ## Finite fibers of the restrictions -/

/-- The antipode fiber of a left restriction, represented as a finite preimage. -/
def leftRestrictionFiber (F : Finset (I^N)) (i : N) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) : Finset (I^N) :=
  F.preimage (leftCutPoint i c) (leftCutPoint_injective i c hc0 hc1).injOn

/-- The antipode fiber of a right restriction, represented as a finite preimage. -/
def rightRestrictionFiber (F : Finset (I^N)) (i : N) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) : Finset (I^N) :=
  F.preimage (rightCutPoint i c) (rightCutPoint_injective i c hc0 hc1).injOn

theorem leftRestrictionFiber_spec
    (p : Ω^ N (UnitSphere E) x) (F : Finset (I^N))
    (hF : IsAntipodeFiber p F) (i : N) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ t : I^N, (t i : ℝ) = c → p t = x) :
    IsAntipodeFiber
      (leftGenLoop p i c hc0.le hc1.le hcut)
      (leftRestrictionFiber F i c hc0 hc1) := by
  intro t
  rw [leftRestrictionFiber, Finset.mem_preimage]
  simpa [leftCutPoint] using hF (leftCutPoint i c t)

theorem rightRestrictionFiber_spec
    (p : Ω^ N (UnitSphere E) x) (F : Finset (I^N))
    (hF : IsAntipodeFiber p F) (i : N) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ t : I^N, (t i : ℝ) = c → p t = x) :
    IsAntipodeFiber
      (rightGenLoop p i c hc0.le hc1.le hcut)
      (rightRestrictionFiber F i c hc0 hc1) := by
  intro t
  rw [rightRestrictionFiber, Finset.mem_preimage]
  simpa [rightCutPoint] using hF (rightCutPoint i c t)

theorem leftRestrictionFiber_card_lt
    (F : Finset (I^N)) (i : N) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    {r : I^N} (hrF : r ∈ F) (hr : c < (r i : ℝ)) :
    (leftRestrictionFiber F i c hc0 hc1).card < F.card := by
  classical
  rw [leftRestrictionFiber, Finset.card_preimage]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨r, hrF, ?_⟩
  simp only [Finset.mem_filter, hrF, true_and]
  intro hrange
  obtain ⟨t, rfl⟩ := hrange
  exact (not_lt_of_ge (leftCutPoint_coord_le i c hc0.le hc1.le t)) hr

theorem rightRestrictionFiber_card_lt
    (F : Finset (I^N)) (i : N) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    {l : I^N} (hlF : l ∈ F) (hl : (l i : ℝ) < c) :
    (rightRestrictionFiber F i c hc0 hc1).card < F.card := by
  classical
  rw [rightRestrictionFiber, Finset.card_preimage]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨l, hlF, ?_⟩
  simp only [Finset.mem_filter, hlF, true_and]
  intro hlrange
  obtain ⟨t, rfl⟩ := hlrange
  exact (not_lt_of_ge (rightCutPoint_coord_ge i c hc0.le hc1.le t)) hl

/-! ## One strict split and the recursive decomposition -/

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
