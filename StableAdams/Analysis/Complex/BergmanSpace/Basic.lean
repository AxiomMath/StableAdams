module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Aesop.Main
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Analysis.Complex.BergmanSpace.AreaMeanValue
public import StableAdams.Analysis.Complex.Montel
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bergman spaces

For an open `U ⊆ ℂ`, `berg U ⊆ L²(U)` is the subspace of classes with a holomorphic representative.

* `norm_sq_eq_integral_L2`: `‖F‖² = ∫ |F|²` in `L²`;
* `norm_rep_le`: for `F ∈ berg U` with holomorphic representative `g` and `closedBall w δ ⊆ U`,
  `π δ² |g w|² ≤ ‖F‖²` (Bergman);
* **`isClosed_berg`**: `berg U` is closed, hence a Hilbert space.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma norm_sq_eq_integral_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have h1 : (inner ℂ F F : ℂ) = ((‖F‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K F
  rw [L2.inner_def] at h1
  have h2 : ∫ x, (inner ℂ (F x) (F x) : ℂ) ∂μ = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2] at h1
  exact_mod_cast h1.symm

/-- **The Bergman space** of `U`: classes in `L²(U)` with a holomorphic representative. -/
def berg (U : Set ℂ) : Submodule ℂ (Lp ℂ 2 (volume.restrict U)) where
  carrier := {F | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (F : ℂ → ℂ) =ᵐ[volume.restrict U] g}
  add_mem' := by
    rintro F G ⟨f, hf, hFf⟩ ⟨g, hg, hGg⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add F G).trans (hFf.add hGg)⟩
  zero_mem' := ⟨0, differentiableOn_const 0, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c F ⟨f, hf, hFf⟩
    exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c F).trans (hFf.const_smul c)⟩

lemma integral_rep_eq {U : Set ℂ} {F : Lp ℂ 2 (volume.restrict U)} {g : ℂ → ℂ}
    (hg : (F : ℂ → ℂ) =ᵐ[volume.restrict U] g) :
    ∫ x in U, ‖g x‖ ^ 2 = ‖F‖ ^ 2 := by
  rw [norm_sq_eq_integral_L2]
  exact integral_congr_ae (hg.mono fun x hx => by rw [hx]) |>.symm

lemma integrableOn_rep_sq {U : Set ℂ} {F : Lp ℂ 2 (volume.restrict U)} {g : ℂ → ℂ}
    (hg : (F : ℂ → ℂ) =ᵐ[volume.restrict U] g) :
    IntegrableOn (fun x => ‖g x‖ ^ 2) U := by
  have hF := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  exact hF.congr (hg.mono fun x hx => by simp only [hx])

/-- **The Bergman estimate for elements of `berg U`.** -/
lemma norm_rep_le {U : Set ℂ} {F : Lp ℂ 2 (volume.restrict U)} {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g U) (hg : (F : ℂ → ℂ) =ᵐ[volume.restrict U] g) {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hball : closedBall w δ ⊆ U) : π * δ ^ 2 * ‖g w‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  refine (bergman_sq hδ (hgd.mono hball)).trans ?_
  rw [← integral_rep_eq hg]
  exact setIntegral_mono_set (integrableOn_rep_sq hg) (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall (ball_subset_closedBall.trans hball))

/-- **The Bergman space is closed in `L²`.** -/
theorem isClosed_berg {U : Set ℂ} (hU : IsOpen U) :
    IsClosed (berg U : Set (Lp ℂ 2 (volume.restrict U))) := by
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨Fs, hFs, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose g hgd hgF using hFs
  have hCs := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hCs
  -- uniform Cauchy on compacta
  have hUC : ∀ K, K ⊆ U → IsCompact K → UniformCauchySeqOn g atTop K := fun K hKU hK => by
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hc : 0 < Real.sqrt π * δ := by positivity
    obtain ⟨N, hN⟩ := hCs (ε * (Real.sqrt π * δ)) (by positivity)
    refine ⟨N, fun m hm n hn w hw => ?_⟩
    have hball : closedBall w δ ⊆ U := (closedBall_subset_cthickening hw δ).trans hsub
    have hrep : ((Fs m - Fs n : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) =ᵐ[volume.restrict U]
        (g m - g n) := (Lp.coeFn_sub _ _).trans ((hgF m).sub (hgF n))
    have hb := norm_rep_le ((hgd m).sub (hgd n)) hrep hδ hball
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd
    rw [dist_eq_norm]
    have hsq : (Real.sqrt π * δ) ^ 2 * ‖(g m - g n) w‖ ^ 2 < (ε * (Real.sqrt π * δ)) ^ 2 := by
      have hπ : (Real.sqrt π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
      calc (Real.sqrt π * δ) ^ 2 * ‖(g m - g n) w‖ ^ 2 = π * δ ^ 2 * ‖(g m - g n) w‖ ^ 2 := by
            rw [mul_pow, hπ]
        _ ≤ ‖Fs m - Fs n‖ ^ 2 := hb
        _ < (ε * (Real.sqrt π * δ)) ^ 2 := by gcongr
    have hlt : (Real.sqrt π * δ) * ‖(g m - g n) w‖ < ε * (Real.sqrt π * δ) := by
      have h0 : 0 ≤ (Real.sqrt π * δ) * ‖(g m - g n) w‖ := by positivity
      have h1 : 0 ≤ ε * (Real.sqrt π * δ) := by positivity
      nlinarith
    have : ‖(g m - g n) w‖ < ε := by
      rw [mul_comm ε] at hlt
      exact lt_of_mul_lt_mul_left hlt hc.le
    simpa using this
  -- the pointwise limit
  have hpt : ∀ w ∈ U, CauchySeq fun n => g n w := fun w hw =>
    ((hUC {w} (singleton_subset_iff.2 hw) isCompact_singleton).cauchySeq (mem_singleton w))
  let G : ℂ → ℂ := fun w => limUnder atTop fun n => g n w
  have hGt : ∀ w ∈ U, Tendsto (fun n => g n w) atTop (𝓝 (G w)) := fun w hw =>
    (hpt w hw).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn g G atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    exact (hUC K hKU hK).tendstoUniformlyOn_of_tendsto fun w hw => hGt w (hKU hw)
  have hGd : DifferentiableOn ℂ G U := hloc.differentiableOn (Eventually.of_forall hgd) hU
  refine ⟨G, hGd, ?_⟩
  -- identification almost everywhere
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume.restrict U), ∀ n, (Fs n : ℂ → ℂ) x = g n x := ae_all_iff.2 hgF
  have hmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hae, hall, hmem] with x hx1 hx2 hx3
  have h1 : Tendsto (fun i => g (ns i) x) atTop (𝓝 (G x)) := (hGt x hx3).comp hns.tendsto_atTop
  have h2 : Tendsto (fun i => g (ns i) x) atTop (𝓝 ((F : ℂ → ℂ) x)) := by
    simpa only [hx2] using hx1
  exact tendsto_nhds_unique h2 h1

section restrict

variable {U V : Set ℂ} (hVU : V ⊆ U)
include hVU

lemma restrict_le_restrict : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl

/-- The restriction `L²(U) → L²(V)`. -/
def resLin : Lp ℂ 2 (volume.restrict U) →ₗ[ℂ] Lp ℂ 2 (volume.restrict V) where
  toFun F := ((Lp.memLp F).mono_measure (restrict_le_restrict hVU)).toLp F
  map_add' F G := by
    apply Lp.ext
    have h1 := MemLp.coeFn_toLp ((Lp.memLp (F + G)).mono_measure (restrict_le_restrict hVU))
    have h2 := MemLp.coeFn_toLp ((Lp.memLp F).mono_measure (restrict_le_restrict hVU))
    have h3 := MemLp.coeFn_toLp ((Lp.memLp G).mono_measure (restrict_le_restrict hVU))
    have h4 := ae_restrict_of_ae_restrict_of_subset hVU (Lp.coeFn_add F G)
    filter_upwards [h1, h2, h3, h4, Lp.coeFn_add (((Lp.memLp F).mono_measure
      (restrict_le_restrict hVU)).toLp F) (((Lp.memLp G).mono_measure (restrict_le_restrict hVU)).toLp G)]
      with x e1 e2 e3 e4 e5
    rw [e5, Pi.add_apply, e1, e2, e3, e4, Pi.add_apply]
  map_smul' c F := by
    apply Lp.ext
    have h1 := MemLp.coeFn_toLp ((Lp.memLp (c • F)).mono_measure (restrict_le_restrict hVU))
    have h2 := MemLp.coeFn_toLp ((Lp.memLp F).mono_measure (restrict_le_restrict hVU))
    have h4 := ae_restrict_of_ae_restrict_of_subset hVU (Lp.coeFn_smul c F)
    filter_upwards [h1, h2, h4, Lp.coeFn_smul c (((Lp.memLp F).mono_measure
      (restrict_le_restrict hVU)).toLp F)] with x e1 e2 e4 e5
    rw [RingHom.id_apply, e5, Pi.smul_apply, e1, e2, e4, Pi.smul_apply]

lemma resLin_coe (F : Lp ℂ 2 (volume.restrict U)) :
    ((resLin hVU F : Lp ℂ 2 (volume.restrict V)) : ℂ → ℂ) =ᵐ[volume.restrict V] F :=
  MemLp.coeFn_toLp ((Lp.memLp F).mono_measure (restrict_le_restrict hVU))

lemma norm_resLin_le (F : Lp ℂ 2 (volume.restrict U)) : ‖resLin hVU F‖ ≤ ‖F‖ := by
  change ‖((Lp.memLp F).mono_measure (restrict_le_restrict hVU)).toLp F‖ ≤ ‖F‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_mono_measure _ (restrict_le_restrict hVU))

/-- **The restriction `L²(U) →L L²(V)`.** -/
def resCLM : Lp ℂ 2 (volume.restrict U) →L[ℂ] Lp ℂ 2 (volume.restrict V) :=
  (resLin hVU).mkContinuous 1 fun F => by rw [one_mul]; exact norm_resLin_le hVU F

lemma resCLM_mem_berg {F : Lp ℂ 2 (volume.restrict U)} (hF : F ∈ berg U) : resCLM hVU F ∈ berg V := by
  obtain ⟨g, hgd, hFg⟩ := hF
  exact ⟨g, hgd.mono hVU, (resLin_coe hVU F).trans (ae_restrict_of_ae_restrict_of_subset hVU hFg)⟩

/-- **Restriction of Bergman spaces.** -/
def bergRes : berg U →L[ℂ] berg V :=
  ((resCLM hVU).comp (berg U).subtypeL).codRestrict (berg V) fun F => resCLM_mem_berg hVU F.2

end restrict

section compact

variable {U V : Set ℂ} (hVU : V ⊆ U)

lemma bergRes_coe (x : berg U) :
    (((bergRes hVU x : berg V) : Lp ℂ 2 (volume.restrict V)) : ℂ → ℂ) =ᵐ[volume.restrict V]
      ((x : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) := resLin_coe hVU (x : Lp ℂ 2 (volume.restrict U))

lemma norm_bergRes_sub_sq_le (hVm : MeasurableSet V) (hfin : volume V ≠ ⊤) {x y : berg U} {g h : ℂ → ℂ}
    (hx : ((x : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) =ᵐ[volume.restrict U] g)
    (hy : ((y : Lp ℂ 2 (volume.restrict U)) : ℂ → ℂ) =ᵐ[volume.restrict U] h) {ε : ℝ}
    (hb : ∀ w ∈ V, ‖g w - h w‖ ≤ ε) :
    ‖bergRes hVU x - bergRes hVU y‖ ^ 2 ≤ (volume V).toReal * ε ^ 2 := by
  have hrep : (((bergRes hVU x - bergRes hVU y : berg V) : Lp ℂ 2 (volume.restrict V)) : ℂ → ℂ)
      =ᵐ[volume.restrict V] g - h := by
    have e1 := Lp.coeFn_sub ((bergRes hVU x : berg V) : Lp ℂ 2 (volume.restrict V))
      ((bergRes hVU y : berg V) : Lp ℂ 2 (volume.restrict V))
    have e2 := bergRes_coe hVU x
    have e3 := bergRes_coe hVU y
    have e4 := ae_restrict_of_ae_restrict_of_subset hVU hx
    have e5 := ae_restrict_of_ae_restrict_of_subset hVU hy
    filter_upwards [e1, e2, e3, e4, e5] with w a1 a2 a3 a4 a5
    rw [Submodule.coe_sub, a1, Pi.sub_apply, a2, a3, a4, a5, Pi.sub_apply]
  rw [show ‖bergRes hVU x - bergRes hVU y‖ =
      ‖((bergRes hVU x - bergRes hVU y : berg V) : Lp ℂ 2 (volume.restrict V))‖ from rfl,
    ← integral_rep_eq hrep]
  calc ∫ w in V, ‖(g - h) w‖ ^ 2 ≤ ∫ w in V, ε ^ 2 := by
        refine setIntegral_mono_on ?_ (integrableOn_const hfin) ?_ fun w hw => ?_
        · exact integrableOn_rep_sq hrep
        · exact hVm
        · have := hb w hw
          have h0 : 0 ≤ ‖g w - h w‖ := norm_nonneg _
          simp only [Pi.sub_apply]
          exact pow_le_pow_left₀ h0 this 2
    _ = (volume V).toReal * ε ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]

/-- **Restriction of Bergman spaces to a relatively compact open subset is a compact operator.** -/
theorem isCompactOperator_bergRes {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    IsCompactOperator (bergRes (subset_closure.trans hVU)) := by
  have : CompleteSpace (berg V) := (isClosed_berg hV).completeSpace_coe
  set hsub : V ⊆ U := subset_closure.trans hVU
  refine (isCompactOperator_iff_isCompact_closure_image_ball (bergRes hsub).toLinearMap one_pos).2 ?_
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have happ : ∀ k : ℕ, ∃ x ∈ ball (0 : berg U) 1,
      dist (y k) (bergRes hsub x) < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨a, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hy k) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, hd⟩
  choose x hx hdx using happ
  choose g hgd hgx using fun k => (x k).2
  have hint : ∀ k, IntegrableOn (fun w => ‖g k w‖ ^ 2) U := fun k => integrableOn_rep_sq (hgx k)
  have hM : ∀ k, ∫ w in U, ‖g k w‖ ^ 2 ≤ 1 := fun k => by
    rw [integral_rep_eq (hgx k)]
    have h1 : ‖x k‖ < 1 := by simpa using hx k
    have h1' : ‖((x k : berg U) : Lp ℂ 2 (volume.restrict U))‖ < 1 := h1
    nlinarith [norm_nonneg ((x k : berg U) : Lp ℂ 2 (volume.restrict U))]
  obtain ⟨φ, hφ, G, hG⟩ := montel_L2 hU hVc hVU hgd hint hM
  have hfinV : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hcau : CauchySeq fun j => bergRes hsub (x (φ j)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set c := (volume V).toReal with hc
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    set η := ε / (c + 1) with hη
    have hη0 : 0 < η := by positivity
    have huc := hG.uniformCauchySeqOn
    rw [Metric.uniformCauchySeqOn_iff] at huc
    obtain ⟨N, hN⟩ := huc η hη0
    refine ⟨N, fun m hm n hn => ?_⟩
    have hb : ∀ w ∈ V, ‖g (φ m) w - g (φ n) w‖ ≤ η := fun w hw => by
      have := hN m hm n hn w (subset_closure hw)
      rw [dist_eq_norm] at this
      exact this.le
    have hsq := norm_bergRes_sub_sq_le hsub hV.measurableSet hfinV (hgx (φ m)) (hgx (φ n)) hb
    rw [dist_eq_norm]
    have hlt : c * η ^ 2 < ε ^ 2 := by
      rw [hη, div_pow]
      have hpos : 0 < (c + 1) ^ 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      have hkey : ε ^ 2 * (c + 1) ^ 2 - c * ε ^ 2 = ε ^ 2 * (c ^ 2 + c + 1) := by ring
      have hpos2 : 0 < ε ^ 2 * (c ^ 2 + c + 1) := by positivity
      linarith
    have h2 : ‖bergRes hsub (x (φ m)) - bergRes hsub (x (φ n))‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hlt
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, isClosed_closure.mem_of_tendsto hz (Eventually.of_forall fun j =>
    subset_closure ⟨x (φ j), hx (φ j), rfl⟩), φ, hφ, ?_⟩
  refine tendsto_of_tendsto_of_dist hz ?_
  have h0 : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h0
  rw [dist_comm]
  exact (hdx (φ j)).le

end compact

end Artin

end StableAdams.EtaleHomotopyType
