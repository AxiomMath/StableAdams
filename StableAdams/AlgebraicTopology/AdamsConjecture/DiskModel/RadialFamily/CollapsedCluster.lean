module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cube parameters collapsed on a cluster

A cube parameter `s` is collapsed on a cluster `C` when it vanishes on `C` and is constant along
`C`:

* `CollapsedOn s C`: `s j k = 0` on `C`, `s j k = s j k'` for `k, k' ∈ C`, and `s j k = s j₀ k` for `j, j₀ ∈ C`;
* **`collapsedOn_smul`**: collapsed clusters are preserved by the scaling `τ · s` — the contraction of the full
  parameter cube to the all-collapsed vertex;
* `collapsedOn_zero`: at the vertex `0` every cluster (in particular `univ`) is collapsed.
-/

open Topology unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {X : Type*} [TopologicalSpace X] (r : C(X, I)) {n : ℕ}

/-- **A cluster on which the parameter is collapsed** (zero inside, constant across). -/
structure CollapsedOn (s : Par n) (C : Finset (Fin n)) : Prop where
  zero : ∀ j ∈ C, ∀ k ∈ C, s j k = 0
  sym : ∀ j, ∀ k ∈ C, ∀ k' ∈ C, (s j k : ℝ) = s j k'
  out : ∀ k, ∀ j ∈ C, ∀ j₀ ∈ C, (s j k : ℝ) = s j₀ k

theorem collapsedOn_smul {s : Par n} {C : Finset (Fin n)} (h : CollapsedOn s C) (τ : I) :
    CollapsedOn (fun j k => τ * s j k) C where
  zero j hj k hk := by rw [h.zero j hj k hk, mul_zero]
  sym j k hk k' hk' := by
    show ((τ * s j k : I) : ℝ) = ((τ * s j k' : I) : ℝ)
    simp only [Set.Icc.coe_mul]
    rw [h.sym j k hk k' hk']
  out k j hj j₀ hj₀ := by
    show ((τ * s j k : I) : ℝ) = ((τ * s j₀ k : I) : ℝ)
    simp only [Set.Icc.coe_mul]
    rw [h.out k j hj j₀ hj₀]

theorem collapsedOn_zero (C : Finset (Fin n)) : CollapsedOn (fun _ _ => (0 : I) : Par n) C :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable {s : Par n} {C : Finset (Fin n)} (h : CollapsedOn s C)

end StableAdams.ArithmeticFractureSquare.Coherent
