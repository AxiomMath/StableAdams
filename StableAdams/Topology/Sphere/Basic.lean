module

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# The sphere `Sⁿ`

This file introduces the notation `StableAdams.SphereKTheory.Sph n` for the `n`-sphere in the model used by the
benchmark statement, namely the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, and records its
basic topological properties.

## Main results

* `StableAdams.SphereKTheory.SphereSpace` — a second name for the same metric model;
* `StableAdams.SphereKTheory.instNonemptySph` — `Sⁿ` is nonempty;
* `StableAdams.SphereKTheory.instCompactSpaceSph` — `Sⁿ` is compact;
* `StableAdams.SphereKTheory.instPathConnectedSpaceSphSucc` — `S^{n+1}` is path connected;

* `StableAdams.SphereKTheory.sphZeroHomeoBool` — `S⁰` is homeomorphic to `Bool`.
-/

namespace StableAdams.SphereKTheory

open Metric

/-- The `n`-sphere, in the model used by the benchmark statement: the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Challenge-independent spelling of the exact metric-sphere model. -/
abbrev SphereSpace (n : ℕ) := Sph n

instance instNonemptySph (n : ℕ) : Nonempty (Sph n) :=
  ⟨⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by simp⟩⟩

instance instCompactSpaceSph (n : ℕ) : CompactSpace (Sph n) :=
  inferInstanceAs (CompactSpace (Metric.sphere _ _))

/-- The rank of `ℝ^{n+2}` is at least two. -/
theorem one_lt_rank_euclideanSpace (n : ℕ) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
  have h : Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 2 : ℕ) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    simp
  rw [h]
  exact_mod_cast Nat.one_lt_succ_succ n

instance instPathConnectedSpaceSphSucc (n : ℕ) : PathConnectedSpace (Sph (n + 1)) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (one_lt_rank_euclideanSpace n) 0 zero_le_one)

section Zero

/-- The two points of `S⁰`, indexed by `Bool`. -/
noncomputable def sphZeroOfBool (b : Bool) : Sph 0 :=
  ⟨EuclideanSpace.single (0 : Fin (0 + 1)) (if b then (1 : ℝ) else -1), by
    rcases b with _ | _ <;> simp⟩

theorem sphZeroOfBool_val_apply (b : Bool) (i : Fin (0 + 1)) :
    (sphZeroOfBool b).1 i = if b then (1 : ℝ) else -1 := by
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  simp [sphZeroOfBool]

/-- Every point of `S⁰` is one of the two points `sphZeroOfBool b`. -/
theorem sphZeroOfBool_surjective : Function.Surjective sphZeroOfBool := by
  rintro ⟨x, hx⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_eq_one] at hx
  have hx' : (x 0 - 1) * (x 0 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hx' with h | h
  · refine ⟨true, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rw [sphZeroOfBool_val_apply, ite_eq_left rfl]
    linarith
  · refine ⟨false, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rw [sphZeroOfBool_val_apply, ite_eq_right (by simp)]
    linarith

theorem sphZeroOfBool_injective : Function.Injective sphZeroOfBool := by
  intro a b hab
  have h : (sphZeroOfBool a).1 0 = (sphZeroOfBool b).1 0 := by rw [hab]
  rw [sphZeroOfBool_val_apply, sphZeroOfBool_val_apply] at h
  rcases a with _ | _ <;> rcases b with _ | _ <;> first | rfl | (norm_num at h)

/-- `S⁰` is a two-point discrete space: it is homeomorphic to `Bool`. -/
noncomputable def sphZeroHomeoBool : Sph 0 ≃ₜ Bool :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective sphZeroOfBool ⟨sphZeroOfBool_injective, sphZeroOfBool_surjective⟩)
    continuous_of_discreteTopology).symm

instance instDiscreteTopologySphZero : DiscreteTopology (Sph 0) :=
  sphZeroHomeoBool.symm.discreteTopology

end Zero

end StableAdams.SphereKTheory
