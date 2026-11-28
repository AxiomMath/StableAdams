module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.HomotopyGroup
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.ChordHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weighted normalized chords

For unit vectors `u`, `w` and `0 ≤ a ≤ 1`, the chord `(1 - a) • u + a • w` is nonzero when `a = 0`
whenever `u = -w` (`weightedChord_ne_zero`), and for `u ≠ -w` its normalization is not `-w`
(`normalize_weightedChord_ne_neg_right`).
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace BigOperators
open Metric Set Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {N E : Type*} [DecidableEq N]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x : UnitSphere E}

/-! ## Weighted normalized chords -/

/-- A chord remains nonzero if its parameter is zero whenever its endpoints
are antipodal. -/
lemma weightedChord_ne_zero {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hzero : u = -w → a = 0) :
    (1 - a) • u + a • w ≠ 0 := by
  by_cases hanti : u = -w
  · rw [hzero hanti, sub_zero, one_smul, zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by simpa [hu])
  · exact chord_ne_zero hu hw hanti ha0 ha1

/-- A nontrivial normalized chord toward `w` cannot land at `-w` unless it
started there. -/
lemma normalize_weightedChord_ne_neg_right {u w : E} (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hanti : u ≠ -w) :
    let r := (1 - a) • u + a • w
    ‖r‖⁻¹ • r ≠ -w := by
  dsimp
  let r : E := (1 - a) • u + a • w
  have hr0 : r ≠ 0 := chord_ne_zero hu hw hanti ha0 ha1
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  intro hnorm
  have hraw : r = ‖r‖ • (-w) := by
    calc
      r = ‖r‖ • (‖r‖⁻¹ • r) := by
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      _ = ‖r‖ • (-w) := by rw [hnorm]
  have hraw' : (1 - a) • u + a • w = (-‖r‖) • w := by
    calc
      (1 - a) • u + a • w = r := rfl
      _ = ‖r‖ • (-w) := hraw
      _ = (-‖r‖) • w := by simp
  have hkey : (1 - a) • u = (-(‖r‖ + a)) • w := by
    calc
      (1 - a) • u = ((1 - a) • u + a • w) - a • w := by module
      _ = (-‖r‖) • w - a • w := by rw [hraw']
      _ = (-(‖r‖ + a)) • w := by module
  have hcoeff : 1 - a = ‖r‖ + a := by
    have hn := congrArg norm hkey
    rw [norm_smul, norm_smul, hu, hw, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg (sub_nonneg.mpr ha1)] at hn
    have hsum : 0 ≤ ‖r‖ + a := add_nonneg (norm_nonneg r) ha0
    rw [abs_neg, abs_of_nonneg hsum] at hn
    exact hn
  have hca : 1 - a ≠ 0 := by
    intro hzero
    rw [hzero] at hcoeff
    nlinarith [hrpos, ha0]
  apply hanti
  apply smul_right_injective E hca
  calc
    (1 - a) • u = (-(‖r‖ + a)) • w := hkey
    _ = (1 - a) • (-w) := by rw [← hcoeff]; module

variable (p : Ω^ N (UnitSphere E) x) (F : Finset (I^N))
variable (i : N) (c : ℝ)

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
