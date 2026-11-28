module

public import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Cauchy integral formula on polydiscs

For `f : ℂⁿ → ℂ` continuous on an open set `U` and holomorphic in each variable separately on `U`
(`SepHolOn f U`), and a closed polydisc `cpoly a r ⊆ U` with positive radii,

  `f y = (2πi)⁻ⁿ ∯_{T(a, r)} (∏ᵢ (ζᵢ - yᵢ))⁻¹ f(ζ) dζ`

for every `y` in the open polydisc (`cauchy_polydisc`). The proof is induction on `n` through
`torusIntegral_succ` and the one-variable formula `DiffContOnCl.circleIntegral_sub_inv_smul`.
-/

noncomputable section

open Complex Set MeasureTheory Function Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- Holomorphy in each variable separately at every point of `U`. -/
def SepHolOn {n : ℕ} (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun t => f (Function.update z i t)) (z i)

/-- The closed polydisc. -/
def cpoly {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i - a i‖ ≤ r i}

/-- The open polydisc. -/
def opoly {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i - a i‖ < r i}

lemma torusMap_mem_cpoly {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (θ : Fin n → ℝ) :
    torusMap a r θ ∈ cpoly a r := fun i => by
  simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (hr i), le_refl]

lemma torusMap_sub_ne {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {y : Fin n → ℂ}
    (hy : y ∈ opoly a r) (θ : Fin n → ℝ) (i : Fin n) : torusMap a r θ i - y i ≠ 0 := by
  intro h
  have h1 : ‖torusMap a r θ i - a i‖ = r i := by
    simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (hr i)]
  rw [sub_eq_zero.1 h] at h1
  exact (hy i).ne h1

/-- **The Cauchy integral formula on polydiscs.** -/
theorem cauchy_polydisc : ∀ {n : ℕ} (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)), IsOpen U →
    ContinuousOn f U → SepHolOn f U → ∀ (a : Fin n → ℂ) (r : Fin n → ℝ), (∀ i, 0 < r i) →
    cpoly a r ⊆ U → ∀ y ∈ opoly a r,
      ((2 * π * I : ℂ) ^ n)⁻¹ • (∯ ζ in T(a, r), (∏ i, (ζ i - y i))⁻¹ • f ζ) = f y
  | 0, f, U, _, _, _, a, r, _, _, y, _ => by
    rw [torusIntegral_dim0]
    simp [Subsingleton.elim a y]
  | n + 1, f, U, hU, hc, hs, a, r, hr, hsub, y, hy => by
    have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
    -- integrability
    have hint : TorusIntegrable (fun ζ => (∏ i, (ζ i - y i))⁻¹ • f ζ) a r := by
      refine Continuous.integrableOn_Icc ?_
      have hcont : ContinuousOn (fun ζ => (∏ i, (ζ i - y i))⁻¹ • f ζ) (cpoly a r ∩
          {ζ | ∀ i, ζ i - y i ≠ 0}) := by
        refine ContinuousOn.smul (f := fun ζ : Fin (n + 1) → ℂ => (∏ i, (ζ i - y i))⁻¹) ?_
          (hc.mono (Set.inter_subset_left.trans hsub))
        refine ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_
        exact Finset.prod_ne_zero_iff.2 fun i _ => hz.2 i
      refine hcont.comp_continuous (by unfold torusMap; fun_prop) fun θ =>
        ⟨torusMap_mem_cpoly a hr0 θ, torusMap_sub_ne a hr0 hy θ⟩
    rw [torusIntegral_succ hint]
    -- the inner integrals
    set y' : Fin n → ℂ := Fin.tail y
    have hy' : y' ∈ opoly (a ∘ Fin.succ) (r ∘ Fin.succ) := fun i => hy i.succ
    have hinner : ∀ x ∈ sphere (a 0) (r 0),
        (∯ ζ in T(a ∘ Fin.succ, r ∘ Fin.succ),
            (∏ i, ((Fin.cons x ζ : Fin (n + 1) → ℂ) i - y i))⁻¹ • f (Fin.cons x ζ)) =
          (x - y 0)⁻¹ • (((2 * π * I : ℂ) ^ n) • f (Fin.cons x y')) := by
      intro x hx
      have hx' : ‖x - a 0‖ = r 0 := by simpa [dist_eq_norm] using hx
      set Ux : Set (Fin n → ℂ) := {ζ | (Fin.cons x ζ : Fin (n + 1) → ℂ) ∈ U}
      have hUx : IsOpen Ux := hU.preimage (by fun_prop)
      have hcx : ContinuousOn (fun ζ : Fin n → ℂ => f (Fin.cons x ζ)) Ux :=
        hc.comp (by fun_prop) fun ζ hζ => hζ
      have hsx : SepHolOn (fun ζ : Fin n → ℂ => f (Fin.cons x ζ)) Ux := by
        intro ζ hζ i
        have := hs _ hζ i.succ
        simpa only [Fin.cons_update, Fin.cons_succ] using this
      have hsubx : cpoly (a ∘ Fin.succ) (r ∘ Fin.succ) ⊆ Ux := by
        intro ζ hζ
        apply hsub
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [hx'.le]
        · simpa using hζ j
      have IH := cauchy_polydisc (fun ζ : Fin n → ℂ => f (Fin.cons x ζ)) Ux hUx hcx hsx
        (a ∘ Fin.succ) (r ∘ Fin.succ) (fun i => hr i.succ) hsubx y' hy'
      have hne : ((2 * π * I : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
      have IH' : (∯ ζ in T(a ∘ Fin.succ, r ∘ Fin.succ), (∏ i, (ζ i - y' i))⁻¹ • f (Fin.cons x ζ))
          = ((2 * π * I : ℂ) ^ n) • f (Fin.cons x y') := by
        rw [← IH, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [← IH', ← torusIntegral_smul]
      congr 1
      funext ζ
      rw [Fin.prod_univ_succ, smul_smul, mul_inv]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, y']
    rw [circleIntegral.integral_congr (hr0 0) hinner]
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hF : DiffContOnCl ℂ (fun t => f (Fin.cons t y')) (ball (a 0) (r 0)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (hr 0).ne']
      intro t ht
      have ht' : ‖t - a 0‖ ≤ r 0 := by simpa [dist_eq_norm] using ht
      have hmem : (Fin.cons t y' : Fin (n + 1) → ℂ) ∈ U := by
        apply hsub
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht'
        · simpa using (hy' j).le
      have := hs _ hmem 0
      simp only [Fin.update_cons_zero, Fin.cons_zero] at this
      exact this.differentiableWithinAt
    have hw : y 0 ∈ ball (a 0) (r 0) := by simpa [dist_eq_norm] using hy 0
    have hcauchy := hF.circleIntegral_sub_inv_smul hw
    have hfun : (fun z : ℂ => (z - y 0)⁻¹ • ((2 * π * I : ℂ) ^ n • f (Fin.cons z y'))) =
        fun z => (2 * π * I : ℂ) ^ n • ((z - y 0)⁻¹ • f (Fin.cons z y')) := by
      funext z; rw [smul_comm]
    rw [hfun, circleIntegral.integral_smul, hcauchy, Fin.cons_self_tail, smul_smul, smul_smul,
      mul_assoc, ← pow_succ, inv_mul_cancel₀ (pow_ne_zero _ h2pi), one_smul]

end SCV

end StableAdams.EtaleHomotopyType
