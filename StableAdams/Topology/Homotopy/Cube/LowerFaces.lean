module

public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unions of lower faces of a cube and their retraction

For a nonempty `S ⊆ Fin k`, the union of the lower faces `{y | ∃ j ∈ S, y j = 0}` is a retract of
the cube: `y ↦ y − (min_{j∈S} y_j) · 1_S`.
Ownership: gamma-spectra helper, namespace `StableAdams.GammaSpaceHomotopyTheory.Serre`.
-/

open scoped unitInterval
open Set

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

/-- The union of the lower faces `y j = 0` for `j ∈ S`. -/
def lowerFaces (k : ℕ) (S : Finset (Fin k)) : Set (Cube k) := {y | ∃ j ∈ S, y j = 0}

theorem isClosed_lowerFaces (k : ℕ) (S : Finset (Fin k)) : IsClosed (lowerFaces k S) := by
  have : lowerFaces k S = ⋃ j ∈ S, (fun y : Cube k => y j) ⁻¹' {0} := by
    ext y; simp [lowerFaces]
  rw [this]
  exact isClosed_biUnion_finset fun j _ => isClosed_singleton.preimage (continuous_apply j)

/-- The minimum of the coordinates in `S`. -/
def lowerMin {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) (y : Cube k) : ℝ :=
  S.inf' hS fun j => (y j : ℝ)

theorem continuous_lowerMin {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) :
    Continuous (lowerMin S hS) := by
  have : lowerMin S hS = S.inf' hS fun j (y : Cube k) => (y j : ℝ) := by
    funext y; simp [lowerMin, Finset.inf'_apply]
  rw [this]
  exact Continuous.finset_inf' hS fun j _ => by fun_prop

theorem lowerMin_le {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (y : Cube k) {j : Fin k}
    (hj : j ∈ S) : lowerMin S hS y ≤ y j :=
  Finset.inf'_le _ hj

theorem lowerMin_nonneg {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (y : Cube k) :
    0 ≤ lowerMin S hS y :=
  (Finset.le_inf'_iff hS _).2 fun j _ => (y j).2.1

theorem lowerMin_eq_zero {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) {y : Cube k}
    (hy : y ∈ lowerFaces k S) : lowerMin S hS y = 0 := by
  obtain ⟨j, hj, hy0⟩ := hy
  refine le_antisymm ?_ (lowerMin_nonneg hS y)
  have := lowerMin_le hS y hj
  rw [hy0] at this; simpa using this

open Classical in
/-- The retraction `y ↦ y − (min_{j∈S} y_j) · 1_S` of the cube onto `lowerFaces k S`. -/
def lowerFacesRetraction {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) :
    C(Cube k, lowerFaces k S) :=
  ⟨fun y => ⟨fun j => toI ((y j : ℝ) - if j ∈ S then lowerMin S hS y else 0), by
      obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS fun j => (y j : ℝ)
      refine ⟨j, hj, ?_⟩
      have : (y j : ℝ) - lowerMin S hS y = 0 := by rw [lowerMin, hjm]; ring
      simp only [hj, ite_true, this]
      exact Subtype.ext (by simp [toI])⟩, by
    refine Continuous.subtype_mk (continuous_pi fun j => continuous_toI.comp ?_) _
    have := continuous_lowerMin S hS
    split_ifs <;> fun_prop⟩

theorem lowerFacesRetraction_apply {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty)
    {y : Cube k} (hy : y ∈ lowerFaces k S) : (lowerFacesRetraction S hS y : Cube k) = y := by
  funext j
  simp only [lowerFacesRetraction, ContinuousMap.coe_mk, lowerMin_eq_zero hS hy, ite_self,
    sub_zero]
  exact toI_coe _

end StableAdams.GammaSpaceHomotopyTheory.Serre
