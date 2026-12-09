module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationWeakDerivative
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.LocalSection
public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LogNormSq
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.ConvexPrescribedSlope
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormComp

@[expose] public section

/-!
# The cutoff with prescribed constant values on the sheets over a point

* `bumpF z₀ A B = 1 - smoothTransition ((|z - z₀|² - A) / (B - A))`: equal to `1` on
  `{|z - z₀|² ≤ A}` and `0` on `{|z - z₀|² ≥ B}`; its `∂̄` vanishes off `{A < |z - z₀|² < B}`.
* `secB_index_inj`: local sections through distinct points of a fibre are distinct.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

/-- The bump in `|z - z₀|²`. -/
def bumpF (z₀ : Fin n → ℂ) (A B : ℝ) (z : Fin n → ℂ) : ℝ :=
  1 - smoothTransition ((rhoC z₀ z - A) / (B - A))

lemma contDiff_bumpF (z₀ : Fin n → ℂ) (A B : ℝ) : ContDiff ℝ ∞ (bumpF z₀ A B) :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    (((contDiff_rhoC z₀).sub contDiff_const).div_const _))

lemma bumpF_of_le {z₀ : Fin n → ℂ} {A B : ℝ} (hAB : A < B) {z : Fin n → ℂ}
    (hz : rhoC z₀ z ≤ A) : bumpF z₀ A B z = 1 := by
  rw [bumpF, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), sub_zero]

lemma bumpF_of_ge {z₀ : Fin n → ℂ} {A B : ℝ} (hAB : A < B) {z : Fin n → ℂ}
    (hz : B ≤ rhoC z₀ z) : bumpF z₀ A B z = 0 := by
  rw [bumpF, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    sub_self]

lemma norm_sub_le_sqrt_rhoC (z₀ z : Fin n → ℂ) : ‖z - z₀‖ ≤ Real.sqrt (rhoC z₀ z) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  rw [Real.le_sqrt (norm_nonneg _) (rhoC_nonneg _ _)]
  have := Finset.single_le_sum (f := fun l => ‖z l - z₀ l‖ ^ 2) (fun l _ => sq_nonneg _)
    (Finset.mem_univ j)
  simpa [rhoC] using this

lemma tsupport_bumpF_subset {z₀ : Fin n → ℂ} {A B : ℝ} (hAB : A < B) :
    tsupport (phC (bumpF z₀ A B)) ⊆ closedBall z₀ (Real.sqrt B) := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  rw [not_le] at h
  have hB : B ≤ rhoC z₀ z := by
    by_contra h'
    rw [not_le] at h'
    have := norm_sub_le_sqrt_rhoC z₀ z
    have := Real.sqrt_le_sqrt h'.le
    linarith
  exact hz (by simp [phC, bumpF_of_ge hAB hB])

lemma hasCompactSupport_bumpF {z₀ : Fin n → ℂ} {A B : ℝ} (hAB : A < B) :
    HasCompactSupport (phC (bumpF z₀ A B)) :=
  (isCompact_closedBall z₀ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_bumpF_subset hAB)

lemma isTest_bumpF (z₀ : Fin n → ℂ) {A B : ℝ} (hAB : A < B) : IsTest (phC (bumpF z₀ A B)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (contDiff_bumpF z₀ A B), hasCompactSupport_bumpF hAB⟩

lemma dbarJ_bumpF_eq_zero {z₀ : Fin n → ℂ} {A B : ℝ} (hAB : A < B) {z : Fin n → ℂ}
    (hz : rhoC z₀ z ≤ A ∨ B ≤ rhoC z₀ z) (j : Fin n) :
    SCV.dbarJ j (phC (bumpF z₀ A B)) z = 0 := by
  set f : ℝ → ℝ := fun t => 1 - smoothTransition ((t - A) / (B - A))
  have hf : ∀ t, HasDerivAt f (-(deriv smoothTransition ((t - A) / (B - A)) * (1 / (B - A)))) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t - A) / (B - A)) (1 / (B - A)) t := by
        simpa using ((hasDerivAt_id' t).sub_const A).div_const (B - A)
      have h2 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
        ((t - A) / (B - A))).hasDerivAt.comp t h1
      exact h2.const_sub 1
  have e : bumpF z₀ A B = fun w => f (rhoC z₀ w) := rfl
  rw [e, dbarJ_phC_comp (hf _).differentiableAt
    ((contDiff_rhoC z₀).differentiable (by simp) z) j, (hf _).deriv]
  have h0 : deriv smoothTransition ((rhoC z₀ z - A) / (B - A)) = 0 := by
    rcases hz with h | h
    · exact deriv_smoothTransition_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact deriv_smoothTransition_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  simp [h0]

variable {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hq : IsCoveringMap q)

/-- **Sections through distinct fibre points are distinct.** -/
lemma secB_index_inj (w : Ω) [Nonempty (q ⁻¹' {w})] {i i' : q ⁻¹' {w}} {z : Fin n → ℂ}
    (hz : z ∈ secDom hq w) (h : secB hq w i z = secB hq w i' z) : i = i' := by
  obtain ⟨z', hz', rfl⟩ := hz
  rw [secB_of_mem hq w i z'.2, secB_of_mem hq w i' z'.2] at h
  set e := trivB hq w
  have h1 := e.apply_symm_apply' (x := i) hz'
  have h2 := e.apply_symm_apply' (x := i') hz'
  have h3 := congrArg Prod.snd (h1.symm.trans ((congrArg e h).trans h2))
  exact h3

end RDom

end StableAdams.EtaleHomotopyType
