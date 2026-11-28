module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Smooth finite-set cut parameters

The existing topological cut localization uses absolute values.  For the signed
Pontryagin--Thom argument we instead need a smooth parameter whose value and
first derivative vanish at every point of a prescribed finite set.

For a finite set `F` in Euclidean space we use

`w_F(x) = ∏ q ∈ F, ‖x - q‖²`

and, for a coordinate hyperplane `x i = c` disjoint from `F`,

`λ(x) = w_F(x) / (w_F(x) + (x i - c)²)`.

Thus `λ = 0` to first order on `F`, while `λ = 1` on the cut hyperplane.
-/

noncomputable section

open scoped BigOperators ContDiff
open Set Function

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- A smooth nonnegative function whose zero set is exactly `F`. -/
def smoothCutWeight (F : Finset D) (x : D) : ℝ :=
  ∏ q ∈ F, ‖x - q‖ ^ 2

lemma smoothCutWeight_nonneg (F : Finset D) (x : D) :
    0 ≤ smoothCutWeight F x := by
  apply Finset.prod_nonneg
  intro q hq
  positivity

lemma smoothCutWeight_eq_zero_iff (F : Finset D) (x : D) :
    smoothCutWeight F x = 0 ↔ x ∈ F := by
  rw [smoothCutWeight, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, hzero⟩
    have hxq : x = q := sub_eq_zero.mp (by simpa using hzero)
    simpa [hxq] using hq
  · intro hx
    exact ⟨x, hx, by simp⟩

lemma smoothCutWeight_pos_iff (F : Finset D) (x : D) :
    0 < smoothCutWeight F x ↔ x ∉ F := by
  constructor
  · intro h hx
    rw [← smoothCutWeight_eq_zero_iff] at hx
    linarith
  · intro hx
    exact lt_of_le_of_ne (smoothCutWeight_nonneg F x)
      (fun h => hx ((smoothCutWeight_eq_zero_iff F x).mp h.symm))

lemma contDiff_smoothCutWeight (F : Finset D) :
    ContDiff ℝ ∞ (smoothCutWeight F) := by
  unfold smoothCutWeight
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : D => (1 : ℝ)))
  | @insert q F hq ih =>
      simp only [Finset.prod_insert hq]
      have hsub : ContDiff ℝ ∞ (fun x : D => x - q) :=
        contDiff_id.sub contDiff_const
      exact (hsub.norm_sq ℝ).mul ih

/-- The chosen coordinate hyperplane misses every point of `F`. -/
def SmoothCutAvoids (F : Finset D) (i : Fin d) (c : ℝ) : Prop :=
  ∀ q ∈ F, q i ≠ c

/-- The everywhere-positive denominator of the smooth cut parameter. -/
def smoothCutDenom (F : Finset D) (i : Fin d) (c : ℝ) (x : D) : ℝ :=
  smoothCutWeight F x + (x i - c) ^ 2

lemma smoothCutDenom_pos (F : Finset D) (i : Fin d) (c : ℝ)
    (havoid : SmoothCutAvoids F i c) (x : D) :
    0 < smoothCutDenom F i c x := by
  rw [smoothCutDenom]
  have hw := smoothCutWeight_nonneg F x
  have hs : 0 ≤ (x i - c) ^ 2 := sq_nonneg _
  rcases hw.eq_or_lt with hw0 | hwpos
  · have hxF : x ∈ F := (smoothCutWeight_eq_zero_iff F x).mp hw0.symm
    have hxc : x i - c ≠ 0 := sub_ne_zero.mpr (havoid x hxF)
    nlinarith [sq_pos_of_ne_zero hxc]
  · linarith

lemma contDiff_smoothCutDenom (F : Finset D) (i : Fin d) (c : ℝ) :
    ContDiff ℝ ∞ (smoothCutDenom F i c) := by
  unfold smoothCutDenom
  have hcoord : ContDiff ℝ ∞ (fun x : D => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_smoothCutWeight F).add ((hcoord.sub contDiff_const).pow 2)

/-- Smooth parameter used to deform a sphere map to its basepoint on a cut. -/
def smoothCutParameter (F : Finset D) (i : Fin d) (c : ℝ) (x : D) : ℝ :=
  smoothCutWeight F x / smoothCutDenom F i c x

lemma contDiff_smoothCutParameter (F : Finset D) (i : Fin d) (c : ℝ)
    (havoid : SmoothCutAvoids F i c) :
    ContDiff ℝ ∞ (smoothCutParameter F i c) := by
  apply (contDiff_smoothCutWeight F).div (contDiff_smoothCutDenom F i c)
  exact fun x => (smoothCutDenom_pos F i c havoid x).ne'

lemma smoothCutParameter_nonneg (F : Finset D) (i : Fin d) (c : ℝ)
    (havoid : SmoothCutAvoids F i c) (x : D) :
    0 ≤ smoothCutParameter F i c x := by
  exact div_nonneg (smoothCutWeight_nonneg F x)
    (smoothCutDenom_pos F i c havoid x).le

lemma smoothCutParameter_le_one (F : Finset D) (i : Fin d) (c : ℝ)
    (havoid : SmoothCutAvoids F i c) (x : D) :
    smoothCutParameter F i c x ≤ 1 := by
  rw [smoothCutParameter, div_le_one (smoothCutDenom_pos F i c havoid x)]
  unfold smoothCutDenom
  nlinarith [sq_nonneg (x i - c)]

lemma smoothCutParameter_of_mem {F : Finset D} {i : Fin d} {c : ℝ} {q : D}
    (hq : q ∈ F) :
    smoothCutParameter F i c q = 0 := by
  rw [smoothCutParameter, (smoothCutWeight_eq_zero_iff F q).mpr hq, zero_div]

lemma smoothCutParameter_of_coord_eq {F : Finset D} {i : Fin d} {c : ℝ}
    (havoid : SmoothCutAvoids F i c) {x : D} (hx : x i = c) :
    smoothCutParameter F i c x = 1 := by
  have hxF : x ∉ F := fun hxmem => havoid x hxmem hx
  have hw : smoothCutWeight F x ≠ 0 :=
    ((smoothCutWeight_pos_iff F x).mpr hxF).ne'
  simp [smoothCutParameter, smoothCutDenom, hx, hw]

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
