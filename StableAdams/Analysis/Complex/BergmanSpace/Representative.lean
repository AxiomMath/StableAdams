module

public import StableAdams.Analysis.Complex.BergmanSpace.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Canonical holomorphic representatives in Bergman spaces

* `rep_unique`: two holomorphic representatives of the same `L²(U)` class agree on `U`.
* `bergRep F`: the holomorphic representative of `F ∈ berg U`, with `differentiableOn_bergRep` and
  `bergRep_ae`.
* **`tendsto_bergRep`**: convergence in `berg U` implies pointwise convergence of the holomorphic
  representatives on `U` (Bergman estimate).
* `bergRep_add`, `bergRep_smul`, `bergRep_sub`: linearity of representatives on `U`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {U : Set ℂ} (hU : IsOpen U)

include hU in
lemma rep_unique {F : Lp ℂ 2 (volume.restrict U)} {g g' : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hg' : DifferentiableOn ℂ g' U) (hF : (F : ℂ → ℂ) =ᵐ[volume.restrict U] g)
    (hF' : (F : ℂ → ℂ) =ᵐ[volume.restrict U] g') : EqOn g g' U :=
  Measure.eqOn_open_of_ae_eq (hF.symm.trans hF') hU hg.continuousOn hg'.continuousOn

/-- The holomorphic representative of a Bergman class. -/
def bergRep (F : berg U) : ℂ → ℂ := (F.2 : (F : Lp ℂ 2 (volume.restrict U)) ∈ berg U).choose

lemma differentiableOn_bergRep (F : berg U) : DifferentiableOn ℂ (bergRep F) U :=
  (F.2 : (F : Lp ℂ 2 (volume.restrict U)) ∈ berg U).choose_spec.1

lemma bergRep_ae (F : berg U) :
    ((F : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) =ᵐ[volume.restrict U] bergRep F :=
  (F.2 : (F : Lp ℂ 2 (volume.restrict U)) ∈ berg U).choose_spec.2

include hU in
lemma bergRep_eq_of {F : berg U} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hF : ((F : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) =ᵐ[volume.restrict U] g) :
    EqOn (bergRep F) g U :=
  rep_unique hU (differentiableOn_bergRep F) hg (bergRep_ae F) hF

include hU in
lemma bergRep_sub (F G : berg U) : EqOn (bergRep (F - G)) (bergRep F - bergRep G) U := by
  refine bergRep_eq_of hU ((differentiableOn_bergRep F).sub (differentiableOn_bergRep G)) ?_
  exact (Lp.coeFn_sub _ _).trans ((bergRep_ae F).sub (bergRep_ae G))

include hU in
lemma bergRep_add (F G : berg U) : EqOn (bergRep (F + G)) (bergRep F + bergRep G) U := by
  refine bergRep_eq_of hU ((differentiableOn_bergRep F).add (differentiableOn_bergRep G)) ?_
  exact (Lp.coeFn_add _ _).trans ((bergRep_ae F).add (bergRep_ae G))

include hU in
lemma bergRep_smul (c : ℂ) (F : berg U) : EqOn (bergRep (c • F)) (c • bergRep F) U := by
  refine bergRep_eq_of hU ((differentiableOn_bergRep F).const_smul c) ?_
  exact (Lp.coeFn_smul _ _).trans ((bergRep_ae F).const_smul c)

include hU in
/-- **Convergence in a Bergman space implies pointwise convergence of representatives.** -/
theorem tendsto_bergRep {Fs : ℕ → berg U} {F : berg U} (hlim : Tendsto Fs atTop (𝓝 F)) {w : ℂ}
    (hw : w ∈ U) : Tendsto (fun n => bergRep (Fs n) w) atTop (𝓝 (bergRep F w)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU w hw
  have hδ2 : 0 < δ / 2 := by positivity
  have hcb : closedBall w (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun n => ‖Fs n - F‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hc : 0 < Real.sqrt π * (δ / 2) := by positivity
  have hbound : ∀ n, ‖bergRep (Fs n) w - bergRep F w‖ ≤ ‖Fs n - F‖ / (Real.sqrt π * (δ / 2)) := by
    intro n
    have hrep : (((Fs n - F : berg U) : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ)
        =ᵐ[volume.restrict U] (bergRep (Fs n) - bergRep F) :=
      (Lp.coeFn_sub _ _).trans ((bergRep_ae (Fs n)).sub (bergRep_ae F))
    have hb := norm_rep_le ((differentiableOn_bergRep (Fs n)).sub (differentiableOn_bergRep F)) hrep
      hδ2 hcb
    have hπ : (Real.sqrt π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    rw [le_div_iff₀ hc]
    have h1 : (‖bergRep (Fs n) w - bergRep F w‖ * (Real.sqrt π * (δ / 2))) ^ 2 ≤ ‖Fs n - F‖ ^ 2 := by
      have : (‖bergRep (Fs n) w - bergRep F w‖ * (Real.sqrt π * (δ / 2))) ^ 2 =
          π * (δ / 2) ^ 2 * ‖(bergRep (Fs n) - bergRep F) w‖ ^ 2 := by
        rw [Pi.sub_apply, mul_pow, mul_pow, hπ]; ring
      rw [this]
      exact hb
    exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2 |> fun h => by
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖bergRep (Fs n) w - bergRep F w‖ *
        (Real.sqrt π * (δ / 2)))] using (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _)
          (by norm_num : (2 : ℕ) ≠ 0)).1 h1
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  simpa using hnorm.div_const (Real.sqrt π * (δ / 2))

section bounded

variable {A : Set ℂ} (hA : IsOpen A) (hfin : volume A ≠ ⊤) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A)
  {M : ℝ} (hM : ∀ w ∈ A, ‖g w‖ ≤ M)

include hA hfin hg hM in
lemma memLp_of_bounded : MemLp g 2 (volume.restrict A) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hfin
  exact MemLp.of_bound (hg.continuousOn.aestronglyMeasurable hA.measurableSet) M
    ((ae_restrict_iff' hA.measurableSet).2 (Eventually.of_forall hM))

/-- **A bounded holomorphic function on a finite-measure open set as a Bergman class.** -/
def bergOfBounded : berg A :=
  ⟨(memLp_of_bounded hA hfin hg hM).toLp g, ⟨g, hg, MemLp.coeFn_toLp (memLp_of_bounded hA hfin hg hM)⟩⟩

include hA in
lemma bergRep_bergOfBounded : EqOn (bergRep (bergOfBounded hA hfin hg hM)) g A :=
  bergRep_eq_of hA hg (MemLp.coeFn_toLp (memLp_of_bounded hA hfin hg hM))

end bounded

end Artin

end StableAdams.EtaleHomotopyType
