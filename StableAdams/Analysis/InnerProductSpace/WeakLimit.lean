module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Weak limits of bounded sequences in a Hilbert space

`exists_weak_limit`: if `‖v k‖ ≤ B` eventually and, for each `i`, `⟪v k, F i⟫` is eventually equal
to `c i`, then some `v₀` with `‖v₀‖ ≤ B` satisfies `⟪v₀, F i⟫ = c i` for all `i`. The proof takes a
weak-* cluster point of the Riesz duals (Banach–Alaoglu); no separability is needed.
-/

open Filter Topology Set
open scoped InnerProductSpace

namespace StableAdams.EtaleHomotopyType

namespace RDom

theorem exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (v : ℕ → H) {B : ℝ} (hv : ∀ᶠ k in atTop, ‖v k‖ ≤ B)
    (F : ι → H) (c : ι → ℂ) (hc : ∀ i, ∀ᶠ k in atTop, ⟪v k, F i⟫_ℂ = c i) :
    ∃ v₀ : H, ‖v₀‖ ≤ B ∧ ∀ i, ⟪v₀, F i⟫_ℂ = c i := by
  set D := InnerProductSpace.toDual ℂ H
  set S : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B
  have hS : IsCompact S := WeakDual.isCompact_closedBall 0 B
  set w : ℕ → WeakDual ℂ H := fun k => StrongDual.toWeakDual (D (v k))
  have hw : Tendsto w atTop (𝓟 S) := by
    refine tendsto_principal.2 (hv.mono fun k hk => ?_)
    change WeakDual.toStrongDual (StrongDual.toWeakDual (D (v k))) ∈ Metric.closedBall 0 B
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [D] using hk
  obtain ⟨ℓ, hℓS, hℓ⟩ := hS.exists_mapClusterPt hw
  refine ⟨D.symm (WeakDual.toStrongDual ℓ), ?_, fun i => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    have : WeakDual.toStrongDual ℓ ∈ Metric.closedBall 0 B := hℓS
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  · rw [InnerProductSpace.toDual_symm_apply]
    have h1 : MapClusterPt (ℓ (F i)) atTop ((fun ℓ' : WeakDual ℂ H => ℓ' (F i)) ∘ w) :=
      hℓ.continuousAt_comp (WeakDual.eval_continuous (F i)).continuousAt
    have h2 : Tendsto ((fun ℓ' : WeakDual ℂ H => ℓ' (F i)) ∘ w) atTop (𝓝 (c i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc i] with k hk
      simp only [Function.comp, w]
      rw [← hk]
      rfl
    have h3 : ClusterPt (ℓ (F i)) (𝓝 (c i)) := ClusterPt.mono h1 h2
    exact eq_of_nhds_neBot h3

end RDom

end StableAdams.EtaleHomotopyType
