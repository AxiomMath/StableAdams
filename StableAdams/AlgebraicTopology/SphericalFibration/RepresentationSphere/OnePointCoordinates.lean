module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Combining one-point compactified coordinates

* `opMap : (Fin k → (Fin 1 → ℂ) ∪ {∞}) → (Fin k → ℂ) ∪ {∞}`: the tuple of finite points `(v_j)` goes to the point
  `(v_j 0)_j`, and any tuple with an infinite coordinate goes to `∞`;
* **`continuous_opMap`**.
-/

noncomputable section

open Topology Filter OnePoint

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {k : ℕ}

/-- The value of a finite point, `0` at `∞`. -/
def opVal (w : OnePoint (Fin 1 → ℂ)) : ℂ := OnePoint.elim w 0 fun v => v 0

open Classical in
/-- **The combination map.** -/
def opMap (w : Fin k → OnePoint (Fin 1 → ℂ)) : OnePoint (Fin k → ℂ) :=
  if ∀ j, w j ≠ ∞ then ((fun j => opVal (w j) : Fin k → ℂ) : OnePoint (Fin k → ℂ)) else ∞

theorem opMap_of_ne {w : Fin k → OnePoint (Fin 1 → ℂ)} (h : ∀ j, w j ≠ ∞) :
    opMap w = ((fun j => opVal (w j) : Fin k → ℂ) : OnePoint (Fin k → ℂ)) := ite_eq_left h

theorem opMap_of_eq {w : Fin k → OnePoint (Fin 1 → ℂ)} {j : Fin k} (h : w j = ∞) : opMap w = ∞ :=
  ite_eq_right fun h' => h' j h

theorem opMap_coe (v : Fin k → Fin 1 → ℂ) :
    opMap (fun j => (v j : OnePoint (Fin 1 → ℂ))) = ((fun j => v j 0 : Fin k → ℂ) : OnePoint (Fin k → ℂ)) :=
  opMap_of_ne fun j => coe_ne_infty _

theorem continuousAt_opVal (v : Fin 1 → ℂ) : ContinuousAt opVal (v : OnePoint (Fin 1 → ℂ)) := by
  rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
  exact (continuous_apply 0).continuousAt

theorem continuous_opMap : Continuous (opMap (k := k)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : ∀ j, w j ≠ ∞
  · have hU : IsOpen {w' : Fin k → OnePoint (Fin 1 → ℂ) | ∀ j, w' j ≠ ∞} := by
      have : {w' : Fin k → OnePoint (Fin 1 → ℂ) | ∀ j, w' j ≠ ∞} = ⋂ j, (fun w' => w' j) ⁻¹' {∞}ᶜ := by
        ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isClosed_infty.isOpen_compl.preimage (continuous_apply j)
    have heq : opMap =ᶠ[𝓝 w] fun w' => ((fun j => opVal (w' j) : Fin k → ℂ) : OnePoint (Fin k → ℂ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun w' h => opMap_of_ne h
    refine ContinuousAt.congr ?_ heq.symm
    refine continuous_coe.continuousAt.comp (continuousAt_pi.2 fun j => ?_)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hw j)
    have := continuousAt_opVal v
    rw [hv] at this
    exact this.comp (f := fun y : Fin k → OnePoint (Fin 1 → ℂ) => y j) (continuous_apply j).continuousAt
  · push Not at hw
    obtain ⟨j₀, hj₀⟩ := hw
    rw [ContinuousAt, opMap_of_eq hj₀, (OnePoint.hasBasis_nhds_infty).tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hT : (((↑) : (Fin 1 → ℂ) → OnePoint (Fin 1 → ℂ)) '' (Metric.closedBall 0 R)ᶜ ∪ {∞}) ∈ 𝓝 (w j₀) := by
      rw [hj₀]
      exact (OnePoint.hasBasis_nhds_infty).mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
    filter_upwards [(continuous_apply j₀).continuousAt.preimage_mem_nhds hT] with w' hw'
    by_cases hall : ∀ j, w' j ≠ ∞
    · rw [opMap_of_ne hall]
      left
      refine ⟨_, fun hmem => ?_, rfl⟩
      rcases hw' with ⟨u, hu, hu'⟩ | hinf
      · apply hu
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        have h2 : ‖opVal (w' j₀)‖ ≤ R := (norm_le_pi_norm _ j₀).trans h1
        have hu'' : w' j₀ = (u : OnePoint (Fin 1 → ℂ)) := hu'.symm
        rw [hu''] at h2
        change ‖u 0‖ ≤ R at h2
        exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h2)).2 fun i => by
          rw [Subsingleton.elim i 0]; exact h2
      · exact absurd hinf (hall j₀)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      rw [opMap_of_eq hj]
      right; rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
