module

public import StableAdams.Topology.Sphere.PuncturedMappingCone
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The `𝒟 → 𝕊` coordinate comparison `M(E ∖ 0 ↪ E) → E ∪ {∞}`

For a finite-dimensional real inner product space `E`:

* `invSt : E ∪ {∞} → S(E ⊕ ℝ)`, inverse stereographic projection from the north pole (`∞ ↦ (0, 1)`), and
  **`stHomeo : E ∪ {∞} ≃ₜ S(E ⊕ ℝ)`** (bijective continuous from compact to Hausdorff);
* **`dToS : C(M(E ∖ 0 ↪ E), E ∪ {∞})`**, `dToS = stHomeo⁻¹ ∘ φ`, with the explicit formulas `dToS_base`
  (the cone point goes to `∞`), `dToS_mcA` (`a ↦ a`), `dToS_mcU` (`(u, t) ↦ t⁻¹ u` for `t ≠ 0`);
* **`dToS_he`**: `dToS` is a homotopy equivalence (`mcSphereHE`).
-/

noncomputable section

open Topology unitInterval StableAdams.SimplicialSpaceRealization Filter Set OnePoint

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The north pole. -/
def northP : SphE E := ⟨((0 : E), 1), by simp⟩

/-- Inverse stereographic projection from the north pole. -/
def invSt (x : OnePoint E) : SphE E := OnePoint.elim x northP fun a => ⟨stA a, stA_mem a⟩

theorem invSt_coe (a : E) : invSt (a : OnePoint E) = ⟨stA a, stA_mem a⟩ := rfl

theorem invSt_infty : invSt (∞ : OnePoint E) = northP := rfl

theorem continuous_stA : Continuous (stA (E := E)) := by
  have hD : ∀ a : E, ‖a‖ ^ 2 + 1 ≠ 0 := fun a => by positivity
  exact ((continuous_const.div (by fun_prop) hD).smul continuous_id).prodMk
    ((by fun_prop : Continuous fun a : E => ‖a‖ ^ 2 - 1).div (by fun_prop) hD)

theorem tendsto_stA [ProperSpace E] : Tendsto (stA (E := E)) (cocompact E) (𝓝 ((0 : E), 1)) := by
  have hr : Tendsto (fun a : E => ‖a‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun a : E => ‖a‖ ^ 2 + 1) (cocompact E) atTop :=
    tendsto_atTop_add_const_right _ 1 ((tendsto_pow_atTop two_ne_zero).comp hr)
  have h1 : Tendsto (fun a : E => ‖a‖ + 1) (cocompact E) atTop := tendsto_atTop_add_const_right _ 1 hr
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine squeeze_zero_norm (a := fun a : E => 4 / (‖a‖ + 1)) (fun a => ?_)
      (tendsto_const_nhds.div_atTop h1)
    have hD : 0 < ‖a‖ ^ 2 + 1 := by positivity
    have hp : 0 < ‖a‖ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ hD hp]
    nlinarith [norm_nonneg a]
  · have : (fun a : E => (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1)) = fun a => 1 - 2 / (‖a‖ ^ 2 + 1) := funext fun a => by
      have hD : ‖a‖ ^ 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    change Tendsto (fun a : E => (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1)) _ _
    rw [this]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop h2)

theorem continuous_invSt [FiniteDimensional ℝ E] : Continuous (invSt (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.tendsto_nhds_infty'.2 ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_subtype_rng.2 (tendsto_stA (E := E))
  | coe a =>
    rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
    exact (((continuous_stA (E := E)).subtype_mk (p := fun p : E × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2 = 1)
      stA_mem).continuousAt (x := a))

/-- The stereographic projection `(x, y) ↦ (1 - y)⁻¹ x`. -/
def stProj (p : SphE E) : E := (1 - p.1.2)⁻¹ • p.1.1

theorem stProj_stA (a : E) : stProj ⟨stA a, stA_mem a⟩ = a := by
  have hD : ‖a‖ ^ 2 + 1 ≠ 0 := by positivity
  have h : 1 - (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1) = 2 / (‖a‖ ^ 2 + 1) := by field_simp; ring
  simp only [stProj, stA]
  rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem stA_snd_lt (a : E) : (stA a).2 < 1 := by
  have hD : 0 < ‖a‖ ^ 2 + 1 := by positivity
  simp only [stA]
  rw [div_lt_one hD]
  linarith

theorem invSt_injective : Function.Injective (invSt (E := E)) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b =>
      have := congrArg (fun p : SphE E => p.1.2) h
      simp only [invSt_infty, invSt_coe, northP] at this
      exact absurd this.symm (stA_snd_lt b).ne
  | coe a =>
    induction y using OnePoint.rec with
    | infty =>
      have := congrArg (fun p : SphE E => p.1.2) h
      simp only [invSt_infty, invSt_coe, northP] at this
      exact absurd this (stA_snd_lt a).ne
    | coe b =>
      have := congrArg stProj h
      rw [invSt_coe, invSt_coe, stProj_stA, stProj_stA] at this
      rw [this]

theorem invSt_surjective : Function.Surjective (invSt (E := E)) := by
  rintro ⟨⟨x, y⟩, hp⟩
  by_cases hy : y = 1
  · subst hy
    have : ‖x‖ ^ 2 = 0 := by linarith
    have hx : x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    subst hx
    exact ⟨∞, rfl⟩
  · have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    have hx2 : ‖x‖ ^ 2 = (1 - y) * (1 + y) := by linarith
    refine ⟨(((1 - y)⁻¹ • x : E) : OnePoint E), Subtype.ext ?_⟩
    have hn : ‖(1 - y)⁻¹ • x‖ ^ 2 = (1 + y) / (1 - y) := by
      rw [norm_smul, mul_pow, hx2, Real.norm_eq_abs, sq_abs, inv_pow]
      field_simp
    have hD : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by field_simp; ring
    rw [invSt_coe]
    simp only [stA]
    rw [hn, hD]
    refine Prod.ext ?_ ?_
    · change (2 / (2 / (1 - y))) • ((1 - y)⁻¹ • x) = x
      rw [smul_smul]
      have : 2 / (2 / (1 - y)) * (1 - y)⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    · change ((1 + y) / (1 - y) - 1) / (2 / (1 - y)) = y
      field_simp
      ring

/-- **`E ∪ {∞} ≃ₜ S(E ⊕ ℝ)`**, inverse stereographic projection. -/
def stHomeo [FiniteDimensional ℝ E] : OnePoint E ≃ₜ SphE E :=
  continuous_invSt.homeoOfEquivCompactToT2 (f := Equiv.ofBijective invSt ⟨invSt_injective, invSt_surjective⟩)

theorem stHomeo_apply [FiniteDimensional ℝ E] (x : OnePoint E) : stHomeo x = invSt x := rfl

variable [Nontrivial E] [FiniteDimensional ℝ E]

/-- **The `𝒟 → 𝕊` coordinate comparison** `M(E ∖ 0 ↪ E) → E ∪ {∞}`. -/
def dToS : C(MC E, OnePoint E) := ((stHomeo (E := E)).symm : C(SphE E, OnePoint E)).comp phiMC

theorem stHomeo_dToS (x : MC E) : stHomeo (dToS x) = phiMC x := by
  simp [dToS]

theorem dToS_base : dToS (mcBase : MC E) = ∞ := by
  apply (stHomeo (E := E)).injective
  rw [stHomeo_dToS, stHomeo_apply, invSt_infty]
  rfl

theorem dToS_mcA (a : E) : dToS (mcA a : MC E) = (a : OnePoint E) := by
  apply (stHomeo (E := E)).injective
  rw [stHomeo_dToS, stHomeo_apply, invSt_coe]
  rfl

theorem stU_eq_stA (u : PU E) {t : ℝ} (ht : t ≠ 0) : stU u t = stA (t⁻¹ • (u : E)) := by
  have hu : 0 < ‖(u : E)‖ := norm_pos_iff.2 u.2
  have hD := den_pos u t
  simp only [stU, stA, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  refine Prod.ext ?_ ?_
  · change (2 * t / (‖(u : E)‖ ^ 2 + t ^ 2)) • (u : E) =
      (2 / ((t ^ 2)⁻¹ * ‖(u : E)‖ ^ 2 + 1)) • (t⁻¹ • (u : E))
    rw [smul_smul]
    congr 1
    field_simp
  · change (‖(u : E)‖ ^ 2 - t ^ 2) / (‖(u : E)‖ ^ 2 + t ^ 2) =
      ((t ^ 2)⁻¹ * ‖(u : E)‖ ^ 2 - 1) / ((t ^ 2)⁻¹ * ‖(u : E)‖ ^ 2 + 1)
    field_simp

theorem dToS_mcU (u : PU E) (t : I) (ht : (t : ℝ) ≠ 0) :
    dToS (mcU u t : MC E) = ((((t : ℝ)⁻¹ • (u : E)) : E) : OnePoint E) := by
  apply (stHomeo (E := E)).injective
  rw [stHomeo_dToS, stHomeo_apply, invSt_coe]
  exact Subtype.ext (stU_eq_stA u ht)

/-- **`dToS` is a homotopy equivalence.** -/
def dToS_he : ContinuousMap.HomotopyEquiv (MC E) (OnePoint E) :=
  mcSphereHE.trans (stHomeo (E := E)).symm.toHomotopyEquiv

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
