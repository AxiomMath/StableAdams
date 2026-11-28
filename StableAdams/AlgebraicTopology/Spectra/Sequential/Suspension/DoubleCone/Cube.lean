module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Collapse
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Realization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeBaseInclusion
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Chart
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet

def leftClock (t : I) : I := Set.projIcc 0 1 zero_le_one (1 - 2 * t)
def rightClock (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * t - 1)

theorem leftClock_coe (t : I) : (leftClock t : ℝ) = max 0 (1 - 2 * (t : ℝ)) := by
  rw [leftClock, Set.coe_projIcc, min_eq_right]
  linarith [t.2.1]

theorem rightClock_coe (t : I) : (rightClock t : ℝ) = max 0 (2 * (t : ℝ) - 1) := by
  rw [rightClock, Set.coe_projIcc, min_eq_right]
  linarith [t.2.2]

@[simp] theorem leftClock_zero : leftClock 0 = 1 := by
  apply Subtype.ext
  norm_num [leftClock_coe]

@[simp] theorem rightClock_zero : rightClock 0 = 0 := by
  apply Subtype.ext
  norm_num [rightClock_coe]

@[simp] theorem leftClock_one : leftClock 1 = 0 := by
  apply Subtype.ext
  norm_num [leftClock_coe]

@[simp] theorem rightClock_one : rightClock 1 = 1 := by
  apply Subtype.ext
  norm_num [rightClock_coe]

theorem leftClock_of_half {t : I} (h : (t : ℝ) = 1 / 2) : leftClock t = 0 := by
  apply Subtype.ext
  norm_num [leftClock_coe, h]

theorem rightClock_of_half {t : I} (h : (t : ℝ) = 1 / 2) : rightClock t = 0 := by
  apply Subtype.ext
  norm_num [rightClock_coe, h]

theorem continuous_leftClock : Continuous leftClock :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))

theorem continuous_rightClock : Continuous rightClock :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

variable (E : Spectrum.{u}) (n : ℕ)

def doubleConeCoordinate (a : |toSSet.obj (E.E n)|) (t : I) :
    |toSSet.obj ((doubleCone E).E n)| :=
  if (t : ℝ) ≤ 1 / 2 then
    (Spectrum.realMap (left E) n).f (coneChart E n a (leftClock t))
  else (Spectrum.realMap (right E) n).f (coneChart E n a (rightClock t))

theorem continuous_doubleConeCoordinate_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {a : Z → |toSSet.obj (E.E n)|} {t : Z → I} (ha : Continuous a) (ht : Continuous t) :
    Continuous fun z ↦ doubleConeCoordinate E n (a z) (t z) := by
  apply Continuous.if_le
  · exact (Spectrum.realMap (left E) n).f.continuous.comp
      (continuous_coneChart_comp E n ha (continuous_leftClock.comp ht))
  · exact (Spectrum.realMap (right E) n).f.continuous.comp
      (continuous_coneChart_comp E n ha (continuous_rightClock.comp ht))
  · exact continuous_subtype_val.comp ht
  · exact continuous_const
  · intro z hz
    rw [leftClock_of_half hz, rightClock_of_half hz]
    exact doubleCone_seam E n (a z)

@[simp] theorem doubleConeCoordinate_base (t : I) :
    doubleConeCoordinate E n (E.rb n) t = (doubleCone E).rb n := by
  unfold doubleConeCoordinate
  split_ifs
  · rw [coneChart_base]
    exact (Spectrum.realMap (left E) n).map_pt
  · rw [coneChart_base]
    exact (Spectrum.realMap (right E) n).map_pt

@[simp] theorem doubleConeCoordinate_zero (a : |toSSet.obj (E.E n)|) :
    doubleConeCoordinate E n a 0 = (doubleCone E).rb n := by
  rw [doubleConeCoordinate, ite_eq_left (by norm_num), leftClock_zero, coneChart_one]
  exact (Spectrum.realMap (left E) n).map_pt

@[simp] theorem doubleConeCoordinate_one (a : |toSSet.obj (E.E n)|) :
    doubleConeCoordinate E n a 1 = (doubleCone E).rb n := by
  rw [doubleConeCoordinate, ite_eq_right (by norm_num), rightClock_one, coneChart_one]
  exact (Spectrum.realMap (right E) n).map_pt

def doubleConeCube {d : ℕ} (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    Ω^ (Fin (d + 1)) (|toSSet.obj ((doubleCone E).E n)|) ((doubleCone E).rb n) :=
  ⟨⟨fun y ↦ doubleConeCoordinate E n (a (Fin.init y)) (y (Fin.last d)),
    continuous_doubleConeCoordinate_comp E n
      (a.1.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))
      (continuous_apply _)⟩, fun y ⟨i, hi⟩ ↦ by
    change doubleConeCoordinate E n (a (Fin.init y)) (y (Fin.last d)) = _
    refine Fin.lastCases (fun h ↦ ?_) (fun j h ↦ ?_) i hi
    · rcases h with h | h <;> rw [h] <;> simp
    · rw [show a (Fin.init y) = E.rb n from a.2 _ ⟨j, h⟩]
      exact doubleConeCoordinate_base E n _⟩

end StableAdams.SequentialMappingCone.OrderedStableSuspension
