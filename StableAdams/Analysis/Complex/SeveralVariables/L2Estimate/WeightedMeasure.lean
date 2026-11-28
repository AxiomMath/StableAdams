module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationWeakDerivative
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Weighted `L²` spaces on an open subset of `ℂⁿ`

For an open `Ω ⊆ ℂⁿ` and a real weight `φ` continuous on `Ω`, `wmeas Ω φ` is Lebesgue measure on `Ω`
with density `e^{-φ}`.

* `aemeasurable_wdens`: the density `e^{-φ}` is a.e. measurable on `Ω`.
* `contDiff_mul_of_tsupport`: the product of a function smooth on `Ω` with a smooth function
  compactly supported in `Ω` is smooth on `ℂⁿ`.
* `theta12 φ₁ φ₂`: the formal adjoint `ϑ₁₂ f = -e^{φ₁} ∑ⱼ ∂ⱼ (e^{-φ₂} fⱼ)` of `∂̄`;
  `IsTestOn Ω`: the test functions compactly supported in `Ω`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

variable {n : ℕ}

/-- Lebesgue measure on `Ω` with density `e^{-φ}`. -/
def wmeas (Ω : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℝ) : Measure (Fin n → ℂ) :=
  (volume.restrict Ω).withDensity fun z => ENNReal.ofReal (Real.exp (-φ z))

lemma aemeasurable_wdens {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ : (Fin n → ℂ) → ℝ}
    (hφ : ContinuousOn φ Ω) :
    AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-φ z))) (volume.restrict Ω) :=
  (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn hφ.neg)).aemeasurable hΩ.measurableSet

/-- **Smooth on `Ω` times smooth compactly supported in `Ω` is smooth.** -/
lemma contDiff_mul_of_tsupport {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {F G : (Fin n → ℂ) → ℂ}
    (hF : ContDiffOn ℝ ∞ F Ω) (hG : ContDiff ℝ ∞ G) (hs : tsupport G ⊆ Ω) :
    ContDiff ℝ ∞ fun z => F z * G z := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · exact (hF.contDiffAt (hΩ.mem_nhds hx)).mul hG.contDiffAt
  · have hx' : x ∉ tsupport G := fun h => hx (hs h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
    simp [hy]

lemma tsupport_mul_subset_right (F G : (Fin n → ℂ) → ℂ) :
    tsupport (fun z => F z * G z) ⊆ tsupport G :=
  closure_mono fun z hz h0 => hz (by simp [h0])

/-- `e^{φ}` as a complex function. -/
def wtInv (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℂ := (Real.exp (φ z) : ℂ)

/-- **The formal adjoint of `∂̄` from `L²(e^{-φ₁})` to `L²(e^{-φ₂})` (0,1)-forms**:
`ϑ₁₂ f = -e^{φ₁} ∑ⱼ ∂ⱼ (e^{-φ₂} fⱼ)`. -/
def theta12 (φ₁ φ₂ : (Fin n → ℂ) → ℝ) (f : Fin n → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  -(wtInv φ₁ z * ∑ j, dzJ j (fun w => wt φ₂ w * f j w) z)

/-- Test functions compactly supported in `Ω`. -/
def IsTestOn (Ω : Set (Fin n → ℂ)) (u : (Fin n → ℂ) → ℂ) : Prop := IsTest u ∧ tsupport u ⊆ Ω

end L2

end StableAdams.EtaleHomotopyType
