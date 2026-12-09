module

public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MollificationHolomorphic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MeanValue
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.LinearCoordinateChange
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# Independence of the mollification radius

**`moll_consistent`**: if `u` is weakly holomorphic on `Ω`, `cpoly z₀ (4r) ⊆ Ω`, `z` lies in the ball of
radius `r` about `z₀` and `0 < ε, δ ≤ r/2`, then `moll ε u z = moll δ u z`.

The function `moll ε u` is holomorphic, so it equals its own mollification by `molN δ`
(`integral_mul_molN`). By Fubini, that mollification is `∫ u(t) k_{ε,δ}(z - t) dt`, where
`k_{ε,δ}(s) = ∫ molN ε (s + w) molN δ w dw` is symmetric in `ε` and `δ` because the mollifiers are
even.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Convolution

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (mulL)

variable {n : ℕ}

lemma molC_neg (ε : ℝ) (w : Fin n → ℂ) : molC ε (-w) = molC ε w := by
  simp only [molC, molN, Pi.neg_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => bumpE_radial ε (norm_neg _)

/-- The double-mollifier kernel. -/
def kern (ε δ : ℝ) (s : Fin n → ℂ) : ℂ := ∫ w, molC ε (s + w) * molC δ w

lemma kern_symm (ε δ : ℝ) (s : Fin n → ℂ) : kern ε δ s = kern δ ε s := by
  unfold kern
  rw [← integral_sub_left_eq_self (fun w => molC ε (s + w) * molC δ w) volume (-s)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [show s + (-s - w) = -w by abel, show -s - w = -(s + w) by abel, molC_neg, molC_neg, mul_comm]

lemma cpoly_subset_ball {z z₀ : Fin n → ℂ} {r R : ℝ} (hz : z ∈ ball z₀ r) (hR : 0 ≤ R) :
    cpoly z (fun _ => R) ⊆ ball z₀ (R + r) := by
  intro w hw
  rw [mem_ball] at hz ⊢
  have h1 : dist w z ≤ R := by
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hR).2 fun i => hw i
  linarith [dist_triangle w z z₀]

/-- **The mollification as an integral against the double kernel.** -/
lemma moll_eq_kern {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℂ) → ℂ} (hu : WeakHol Ω u)
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hK : cpoly z₀ (fun _ => 4 * r) ⊆ Ω) {ε δ : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ r / 2) (hδ : 0 < δ) (hδ' : δ ≤ r / 2) {z : Fin n → ℂ}
    (hz : z ∈ ball z₀ r) :
    moll ε u z = ∫ t, (cpoly z₀ (fun _ => 4 * r)).indicator u t * kern ε δ (z - t) := by
  classical
  set K := cpoly z₀ (fun _ => 4 * r)
  have hKc : IsCompact K := isCompact_cpoly _ _
  have hKu : Integrable (K.indicator u) :=
    (hu.1.integrableOn_compact_subset hK hKc).integrable_indicator hKc.isClosed.measurableSet
  obtain ⟨hcs, hhol⟩ := moll_holo hu hr hK hε (by linarith)
  -- the mean-value property for `moll ε u`
  have hsubb : cpoly z (fun _ => r) ⊆ ball z₀ (2 * r) := by
    rw [two_mul]; exact cpoly_subset_ball hz hr.le
  have h1 : ∫ w, moll ε u (z + w) * (molN δ w : ℂ) = moll ε u z :=
    integral_mul_molN isOpen_ball hcs.continuousOn (sepHolOn_of_differentiableOn isOpen_ball hhol)
      hδ (by linarith) hsubb
  -- expanding the mollification
  have h2 : ∀ w, moll ε u (z + w) * (molN δ w : ℂ) =
      (∫ t, K.indicator u t * molC ε (z + w - t)) * molC δ w := by
    intro w
    by_cases hw : w ∈ cpoly 0 (fun _ => δ)
    · have hsub : cpoly (z + w) (fun _ => ε) ⊆ K := by
        intro t ht i
        have h1 : ‖t i - (z i + w i)‖ ≤ ε := by simpa using ht i
        have h2 : ‖w i‖ ≤ δ := by simpa using hw i
        have h3 : ‖z i - z₀ i‖ < r := by
          rw [mem_ball, dist_eq_norm] at hz
          exact lt_of_le_of_lt (norm_le_pi_norm (z - z₀) i) hz
        calc ‖t i - z₀ i‖ = ‖(t i - (z i + w i)) + w i + (z i - z₀ i)‖ := by ring_nf
          _ ≤ ‖t i - (z i + w i)‖ + ‖w i‖ + ‖z i - z₀ i‖ := norm_add₃_le
          _ ≤ 4 * r := by linarith
      rw [moll_eq_conv u hε hsub, convolution_def]
      rfl
    · rw [show (molN δ w : ℂ) = molC δ w from rfl, molC_eq_zero_of_notMem hδ hw, mul_zero,
        mul_zero]
  -- Fubini
  obtain ⟨C, hC⟩ := (hasCompactSupport_molC (n := n) hε).exists_bound_of_continuous
    (contDiff_molC ε).continuous
  have hint : Integrable (uncurry fun (w t : Fin n → ℂ) =>
      K.indicator u t * molC ε (z + w - t) * molC δ w) (volume.prod volume) := by
    have hg : Integrable (fun p : (Fin n → ℂ) × (Fin n → ℂ) =>
        (C * ‖molC δ p.1‖) * ‖K.indicator u p.2‖) (volume.prod volume) :=
      Integrable.mul_prod
        ((((contDiff_molC (n := n) δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_molC hδ)).norm).const_mul C) hKu.norm
    refine hg.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hm1 : AEStronglyMeasurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) => K.indicator u p.2)
          (volume.prod volume) :=
        hKu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => molC ε (z + p.1 - p.2) :=
        (contDiff_molC ε).continuous.comp (by fun_prop)
      have hm3 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => molC δ p.1 :=
        (contDiff_molC δ).continuous.comp continuous_fst
      exact (hm1.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable
    · change ‖K.indicator u p.2 * molC ε (z + p.1 - p.2) * molC δ p.1‖ ≤ _
      rw [norm_mul, norm_mul]
      have := hC (z + p.1 - p.2)
      calc ‖K.indicator u p.2‖ * ‖molC ε (z + p.1 - p.2)‖ * ‖molC δ p.1‖
          ≤ ‖K.indicator u p.2‖ * C * ‖molC δ p.1‖ := by gcongr
        _ = C * ‖molC δ p.1‖ * ‖K.indicator u p.2‖ := by ring
  rw [← h1]
  simp_rw [h2, ← integral_mul_const]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [kern, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [show z + w - t = z - t + w by abel]
  ring

/-- **Independence of the mollification radius.** -/
theorem moll_consistent {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℂ) → ℂ} (hu : WeakHol Ω u)
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hK : cpoly z₀ (fun _ => 4 * r) ⊆ Ω) {ε δ : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ r / 2) (hδ : 0 < δ) (hδ' : δ ≤ r / 2) {z : Fin n → ℂ}
    (hz : z ∈ ball z₀ r) : moll ε u z = moll δ u z := by
  rw [moll_eq_kern hu hr hK hε hε' hδ hδ' hz, moll_eq_kern hu hr hK hδ hδ' hε hε' hz]
  simp_rw [kern_symm ε δ]

end SCV

end StableAdams.EtaleHomotopyType
