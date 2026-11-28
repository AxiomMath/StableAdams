module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ClosedForms
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.DbarSolution

@[expose] public section

/-!
# Weak solutions of `∂̄u = ∂̄h` on `X`

`exists_weak_dbar_X`: for a test function `h` on the finite covering `X`, there is
`u ∈ L²(X, e^{-(φ-2ψ)∘q})` with
`‖u‖²_{φ-2ψ} ≤ 2 ∑ⱼ ‖∂̄ⱼh‖²_{φ-ψ-γ}` and `∫ u ∂̄ⱼG = -∫ (∂̄ⱼh) G` for all test functions `G`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

/-- The test form `e^{φ₂∘q} conj G` in the `j`-th slot. -/
def slotFormX (q : X → Ω) (φ₂ : (Fin n → ℂ) → ℝ) (j : Fin n) (G : X → ℂ) : Fin n → X → ℂ :=
  Pi.single j fun y => wtInv φ₂ (q y) * conj (G y)

include hΩ in
lemma slotFormX_mem {φ₂ : (Fin n → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω) (j : Fin n)
    {G : X → ℂ} (hG : NiceX hq G) : slotFormX q φ₂ j G ∈ testFormsX hq := by
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [slotFormX, Pi.single_eq_same]
    exact NiceX.mul_left hq (smoothX_wtInv hq hΩ hφ₂) (NiceX.conj hq hG)
  · simp only [slotFormX, Pi.single_eq_of_ne hij]
    exact NiceX.zero hq

include hΩ in
lemma theta12X_slotFormX (φ₁ φ₂ : (Fin n → ℂ) → ℝ) (j : Fin n) {G : X → ℂ} (hG : SmoothX hq G)
    (y : X) :
    theta12X hq φ₁ φ₂ (slotFormX q φ₂ j G) y = -(wtInv φ₁ (q y) * conj (dbarX hq j G y)) := by
  classical
  simp only [theta12X]
  rw [Finset.sum_eq_single j]
  · have e : (fun y' => wt φ₂ (q y') * slotFormX q φ₂ j G j y') = fun y' => conj (G y') := by
      funext y'; simp only [slotFormX, Pi.single_eq_same]
      rw [← mul_assoc, wt_mul_wtInv, one_mul]
    rw [e, dzX_conj hq hG j y]
  · intro i _ hij
    have e : (fun y' => wt φ₂ (q y') * slotFormX q φ₂ j G i y') = fun _ => 0 := by
      funext y'; simp [slotFormX, Pi.single_eq_of_ne hij]
    rw [e]
    change dzJ i (fun _ : Fin n → ℂ => (0 : ℂ)) (q y : Fin n → ℂ) = 0
    simp [dzJ]
  · simp

lemma wmeasX_ac {w₁ w₂ : (Fin n → ℂ) → ℝ} (hw₂ : ContinuousOn w₂ Ω) :
    wmeasX hΩ hq hsurj hne w₁ ≪ wmeasX hΩ hq hsurj hne w₂ :=
  (withDensity_absolutelyContinuous _ _).trans (muX_ac_wmeasX hΩ hq hsurj hne hw₂)

variable {φ ψ γ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
  (hγ : ContinuousOn γ Ω)

set_option maxHeartbeats 1600000 in
include hfin hφ hψ hγ in
/-- **Weak solutions of `∂̄u = ∂̄h` on `X`**, with Hörmander's bound for `c = e^{-γ}`. -/
theorem exists_weak_dbar_X
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {η : ℕ → X → ℂ} (hη : ∀ m, NiceX hq (η m)) (hη1n : ∀ m y, ‖η m y‖ ≤ 1)
    (hη1s : ∀ m y, ‖1 - η m y‖ ≤ 1)
    (hηgz : ∀ m y, ∑ j, ‖dzX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hηgb : ∀ m y, ∑ j, ‖dbarX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hη1 : ∀ y, ∀ᶠ m in atTop, ∀ᶠ y' in 𝓝 y, η m y' = 1)
    {h : X → ℂ} (hh : NiceX hq h) :
    ∃ u : X → ℂ, MemLp u 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ∧
      (eLpNorm u 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z)).toReal ^ 2 ≤
        2 * ∑ j, (eLpNorm (dbarX hq j h) 2
          (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z)).toReal ^ 2 ∧
      ∀ j G, NiceX hq G →
        ∫ z, pushF q (fun y => u y * dbarX hq j G y) z =
          -∫ z, pushF q (fun y => dbarX hq j h y * G y) z := by
  classical
  have hφ₁ := contDiffOn_w1 hφ hψ
  have hφ₂ := contDiffOn_w2 hφ hψ
  have hw₃ : ContinuousOn (fun z => φ z - ψ z - γ z) Ω := hφ₂.continuousOn.sub hγ
  set ι := iotaLX hΩ hq hfin hsurj hne hφ₂.continuousOn
  set g := ι (dbarFormX hΩ hq hh)
  have hgj : ∀ j, (g j : X → ℂ) =ᵐ[wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z]
      dbarX hq j h := fun j =>
    (wmeasX_ac hΩ hq hsurj hne hφ₂.continuousOn).ae_le (memLp_wmeasX_niceX hΩ hq hfin hsurj hne
      (NiceX.dbarX hΩ hq hh j) hφ₂.continuousOn).coeFn_toLp
  have hgγ : ∀ j, MemLp (g j : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z) :=
    fun j => (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hh j) hw₃).ae_eq
      (hgj j).symm
  obtain ⟨u, hun, hu⟩ := exists_L2_dbar_X hΩ hq hfin hsurj hne hφ hψ hγ hpos hη hη1n hη1s hηgz
    hηgb hη1 (iotaLX_dbar_mem hΩ hq hfin hsurj hne hφ₂ hh) hgγ
  refine ⟨u, Lp.memLp u, ?_, fun j G hG => ?_⟩
  · have e : ∀ j, eLpNorm (g j : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z) =
        eLpNorm (dbarX hq j h) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z) := fun j =>
      eLpNorm_congr_ae (hgj j)
    have h2 := pow_le_pow_left₀ (norm_nonneg u) hun 2
    rw [Real.sq_sqrt (by positivity), Lp.norm_def] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e j]
  set f : testFormsX hq := ⟨slotFormX q (fun z => φ z - ψ z) j G,
    slotFormX_mem hΩ hq hφ₂ j hG⟩
  have h1 := hu f
  -- the left side
  have hL : ⟪thetaLX hΩ hq hfin hsurj hne hφ₁ hφ₂ f, u⟫_ℂ =
      -∫ z, pushF q (fun y => dbarX hq j G y * (u : X → ℂ) y) z := by
    rw [show thetaLX hΩ hq hfin hsurj hne hφ₁ hφ₂ f = (memLp_wmeasX_niceX hΩ hq hfin hsurj hne
      (NiceX.theta12X hΩ hq hφ₁ hφ₂ f.2) hφ₁.continuousOn).toLp _ from rfl,
      inner_toLpX hΩ hq hfin hsurj hne hφ₁.continuousOn, ← integral_neg]
    congr 1; funext z
    rw [← pushF_neg hfin]
    congr 1; funext y
    have ht : theta12X hq (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) f.1 y =
        -(wtInv (fun z => φ z - 2 * ψ z) (q y) * conj (dbarX hq j G y)) :=
      theta12X_slotFormX hΩ hq _ _ j hG.1 y
    rw [ht]
    have he := wt_mul_wtInv (fun z => φ z - 2 * ψ z) (q y)
    simp only [map_neg, map_mul, Complex.conj_conj, wtInv, Complex.conj_ofReal] at he ⊢
    linear_combination (-(dbarX hq j G y * (u : X → ℂ) y)) * he
  -- the right side
  have hR : ⟪g, ι f⟫_ℂ = conj (∫ z, pushF q (fun y => dbarX hq j h y * G y) z) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · rw [show g j = (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hh j)
          hφ₂.continuousOn).toLp _ from rfl, iotaLX_apply,
        inner_toLp_toLpX hΩ hq hfin hsurj hne hφ₂.continuousOn, ← integral_conj]
      congr 1; funext z
      rw [pushF_conj hfin]
      congr 1; funext y
      change conj (dbarX hq j h y) * (wt (fun z => φ z - ψ z) (q y) *
        slotFormX q (fun z => φ z - ψ z) j G j y) = _
      simp only [slotFormX, Pi.single_eq_same, map_mul]
      rw [← mul_assoc (wt (fun z => φ z - ψ z) (q y : Fin n → ℂ)), wt_mul_wtInv, one_mul]
    · intro i _ hij
      rw [show g i = (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hh i)
          hφ₂.continuousOn).toLp _ from rfl, iotaLX_apply,
        inner_toLp_toLpX hΩ hq hfin hsurj hne hφ₂.continuousOn]
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
      refine pushF_eq_zero fun y _ => ?_
      change conj (dbarX hq i h y) * (wt (fun z => φ z - ψ z) (q y) *
        slotFormX q (fun z => φ z - ψ z) j G i y) = 0
      simp [slotFormX, Pi.single_eq_of_ne hij]
    · simp
  rw [← inner_conj_symm, hL, hR] at h1
  have h2 := congrArg conj h1
  simp only [Complex.conj_conj, map_neg] at h2
  have e : ∫ z, pushF q (fun y => u y * dbarX hq j G y) z =
      ∫ z, pushF q (fun y => dbarX hq j G y * (u : X → ℂ) y) z := by
    congr 1; funext z; congr 1; funext y; ring
  linear_combination e - h2

end RDom

end StableAdams.EtaleHomotopyType
