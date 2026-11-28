module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Measure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.PartitionOfUnity
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.L2NormSq
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate

@[expose] public section

/-!
# Compactly supported smooth functions on `X` are square-integrable

* `SheetCut.tsupport_lift_subset`: the lifted cutoff `S.lift` of a sheet cutoff `S` has topological
  support inside the image of the support of the chart cutoff under the section `sec hq S.x`.
* `memLp_niceX`: a compactly supported smooth function on `X` is in `L²(μ_X)`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

namespace SheetCut

variable {hq} (S : SheetCut hq)

include hΩ in
lemma tsupport_lift_subset : tsupport S.lift ⊆ sec hq S.x '' tsupport (phC S.ρ) :=
  tsupport_lb_subset hΩ hq S.sub S.tsupport_phC_sub
    (S.compact.comp_left Complex.ofReal_zero)

end SheetCut

section pieces

variable {hq} [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin in
/-- Compactly supported smooth functions on `X` are in `L²(μX)`. -/
lemma memLp_niceX {G : X → ℂ} (hG : NiceX hq G) : MemLp G 2 (muX hΩ hq hsurj hne) := by
  have hc := hG.1.continuous hΩ hq
  rw [memLp_iff]
  suffices h2 : eLpNorm G 2 (muX hΩ hq hsurj hne) ^ 2 < ⊤ by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h] at h2; simp at h2
  rw [eLpNorm_two_sq _ _ hc.aestronglyMeasurable, lintegral_muX' hΩ hq hfin hsurj hne ((hc.enorm.measurable.pow_const 2).aemeasurable)]
  have hpc : Continuous (pushF q fun x => ‖G x‖ ^ 2) :=
    continuous_pushF hΩ hq hfin ((hc.norm.pow 2)) (hG.2.comp_left (g := fun v : ℂ => ‖v‖ ^ 2) (by simp))
  have hpi : Integrable (pushF q fun x => ‖G x‖ ^ 2) :=
    hpc.integrable_of_hasCompactSupport (hasCompactSupport_pushF hq
      (hG.2.comp_left (g := fun v : ℂ => ‖v‖ ^ 2) (by simp)))
  have e : (fun z => pushF q (fun x => ‖G x‖ₑ ^ 2) z) =
      fun z => ENNReal.ofReal (pushF q (fun x => ‖G x‖ ^ 2) z) := by
    funext z
    rw [ofReal_pushF hfin fun x => sq_nonneg _]
    congr 1; funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e]
  exact hpi.lintegral_lt_top

end pieces

end RDom

end StableAdams.EtaleHomotopyType
