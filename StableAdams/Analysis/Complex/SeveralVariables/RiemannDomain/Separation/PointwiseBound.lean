module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeylLemma
public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.SubMeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.LinearCoordinateChange
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# Pointwise bounds for holomorphic functions on a finite covering

* `exists_section_ball`: over a ball in `Ω` the covering has a continuous section through any point
  of the fibre over the centre (balls are simply connected).
* `eventuallyEq_sec_of_section`: such a section agrees near each point with the local section `sec`.
* `ofReal_sq_norm_le`: for `σ` holomorphic on every sheet, `ε < R < R'` and `ball (q x) R' ⊆ Ω`:
  `|σ x|² ≤ (ε⁻² β)ⁿ · sup_{cpoly (q x) ε} e^{w} · ‖σ‖²_{L²(X, e^{-w∘q})}`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

include hq in
/-- **Sections over balls.** -/
lemma exists_section_ball (x : X) {R : ℝ} (hR : 0 < R)
    (hB : ball (q x : Fin n → ℂ) R ⊆ Ω) :
    ∃ L : (Fin n → ℂ) → X, L (q x) = x ∧
      (∀ z ∈ ball (q x : Fin n → ℂ) R, ((q (L z) : Ω) : Fin n → ℂ) = z) ∧
      ContinuousOn L (ball (q x : Fin n → ℂ) R) := by
  classical
  set A := ball (q x : Fin n → ℂ) R
  haveI : ContractibleSpace A := (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hR⟩
  haveI : LocallyPathConnectedSpace A := (convex_ball _ _).locallyPathConnectedSpace
  let f : C(A, Ω) := ⟨fun a => ⟨a.1, hB a.2⟩, continuous_subtype_val.subtype_mk _⟩
  let a₀ : A := ⟨q x, mem_ball_self hR⟩
  have he : q x = f a₀ := rfl
  obtain ⟨F, ⟨hF0, hFq⟩, -⟩ := hq.existsUnique_continuousMap_lifts f a₀ x he
  refine ⟨fun z => if hz : z ∈ A then F ⟨z, hz⟩ else x, ?_, fun z hz => ?_, ?_⟩
  · change (if hz : (q x : Fin n → ℂ) ∈ A then F ⟨(q x : Fin n → ℂ), hz⟩ else x) = x
    rw [dite_eq_left (mem_ball_self hR)]
    exact hF0
  · change ((q (if hz : z ∈ A then F ⟨z, hz⟩ else x) : Ω) : Fin n → ℂ) = z
    rw [dite_eq_left hz]
    have := congrFun hFq ⟨z, hz⟩
    simp only [comp_apply] at this
    rw [this]
    rfl
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    convert F.continuous using 1
    funext a
    change (if hz : (a : Fin n → ℂ) ∈ A then F ⟨a, hz⟩ else x) = F a
    rw [dite_eq_left a.2]

include hΩ in
/-- Continuous sections agree locally with the local sections `sec`. -/
lemma eventuallyEq_sec_of_section {L : (Fin n → ℂ) → X} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (hL : ContinuousOn L V) (hqL : ∀ z ∈ V, ((q (L z) : Ω) : Fin n → ℂ) = z) {z : Fin n → ℂ}
    (hz : z ∈ V) : L =ᶠ[𝓝 z] sec hq (L z) := by
  set y := L z
  have hqy : ((q y : Ω) : Fin n → ℂ) = z := hqL z hz
  obtain ⟨φ, hyφ, hqφ⟩ := hq.isLocalHomeomorph y
  have hsrc : φ.source ∈ 𝓝 y := φ.open_source.mem_nhds hyφ
  have h1 : ∀ᶠ z' in 𝓝 z, L z' ∈ φ.source :=
    (hL.continuousAt (hV.mem_nhds hz)).eventually hsrc
  have h2 : ∀ᶠ z' in 𝓝 z, sec hq y z' ∈ φ.source := by
    have := (continuousAt_sec hΩ hq y).eventually (by rw [sec_self]; exact hsrc)
    rwa [hqy] at this
  have h3 : ∀ᶠ z' in 𝓝 z, ((q (L z') : Ω) : Fin n → ℂ) = z' := by
    filter_upwards [hV.mem_nhds hz] with z' hz'
    exact hqL z' hz'
  have h4 : ∀ᶠ z' in 𝓝 z, ((q (sec hq y z') : Ω) : Fin n → ℂ) = z' := by
    have := q_sec_eventually hΩ hq y
    rwa [hqy] at this
  filter_upwards [h1, h2, h3, h4] with z' hz1 hz2 hz3 hz4
  refine φ.injOn hz1 hz2 ?_
  rw [← hqφ]
  exact Subtype.ext (hz3.trans hz4.symm)

lemma cpoly_subset_ball {z : Fin n → ℂ} {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') :
    cpoly z (fun _ => R) ⊆ ball z R' := fun w hw => by
  rw [mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hR).2 fun i => by simpa using hw i) hRR

section bound

variable (hfin : ∀ w, (q ⁻¹' {w}).Finite) [MeasurableSpace X] [BorelSpace X]
  (hsurj : Surjective q) (hne : Ω.Nonempty)

omit [T2Space X] in
include hfin in
lemma le_pushF_ennreal {G : X → ℝ≥0∞} {z : Fin n → ℂ} {y : X}
    (hy : ((q y : Ω) : Fin n → ℂ) = z) : G y ≤ pushF q G z := by
  classical
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z)]
  exact Finset.single_le_sum (f := G) (fun _ _ => zero_le)
    ((finite_fib hfin z).mem_toFinset.2 hy)

set_option maxHeartbeats 1600000 in
include hΩ hq hfin in
/-- **The pointwise bound** for functions holomorphic on every sheet. -/
theorem ofReal_sq_norm_le {σ : X → ℂ} (hσ : HoloX hq σ) (x : X) {ε R R' : ℝ} (hε : 0 < ε)
    (hεR : ε < R) (hRR : R < R') (hB : ball (q x : Fin n → ℂ) R' ⊆ Ω)
    {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {S : ℝ}
    (hS : ∀ z ∈ cpoly (q x : Fin n → ℂ) (fun _ => ε), Real.exp (w z) ≤ S) :
    ENNReal.ofReal (‖σ x‖ ^ 2) ≤
      ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n * S) *
        eLpNorm σ 2 (wmeasX hΩ hq hsurj hne w) ^ 2 := by
  have hR' : 0 < R' := by linarith
  obtain ⟨L, hLx, hqL, hLc⟩ := exists_section_ball hq x hR' hB
  set U := ball (q x : Fin n → ℂ) R'
  set h : (Fin n → ℂ) → ℂ := fun z => σ (L z)
  have hhd : DifferentiableOn ℂ h U := by
    intro z hz
    have he := eventuallyEq_sec_of_section hΩ hq isOpen_ball hLc hqL hz
    have hz' : z ∈ secDomX hq (L z) := by
      haveI : Nonempty (q ⁻¹' {q (L z)}) := ⟨⟨L z, rfl⟩⟩
      have := mem_secDom hq (q (L z))
      rwa [hqL z hz] at this
    have hd : DifferentiableAt ℂ (lift hq σ (L z)) z :=
      (hσ (L z)).differentiableAt ((isOpen_secDomX hΩ hq (L z)).mem_nhds hz')
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [he] with z' hz'
    simp only [h, lift, hz']
  have hsub : cpoly (q x : Fin n → ℂ) (fun _ => R) ⊆ U := cpoly_subset_ball (by linarith) hRR
  have hmv := norm_sq_le_integral_cpoly isOpen_ball hhd.continuousOn
    (sepHolOn_of_differentiableOn isOpen_ball hhd) hε hεR hsub
  have hhx : h (q x) = σ x := by simp only [h, hLx]
  rw [hhx] at hmv
  set K : Set (Fin n → ℂ) := cpoly 0 (fun _ => ε)
  have hK : IsCompact K := isCompact_cpoly 0 _
  have hKU : ∀ v ∈ K, (q x : Fin n → ℂ) + v ∈ cpoly (q x : Fin n → ℂ) (fun _ => ε) :=
    fun v hv i => by simpa using (mem_cpoly_zero.1 hv) i
  have hKU' : ∀ v ∈ K, (q x : Fin n → ℂ) + v ∈ U := fun v hv =>
    hsub fun i => le_trans ((hKU v hv) i) hεR.le
  have hcK : ContinuousOn (fun v => ‖h ((q x : Fin n → ℂ) + v)‖ ^ 2) K :=
    (continuous_norm.comp_continuousOn (hhd.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn fun v hv => hKU' v hv)).pow 2
  set G : X → ℝ≥0∞ := fun y => ENNReal.ofReal (‖σ y‖ ^ 2 * Real.exp (-w (q y)))
  have hpt : ∀ v ∈ K, ENNReal.ofReal (‖h ((q x : Fin n → ℂ) + v)‖ ^ 2) ≤
      ENNReal.ofReal S * pushF q G ((q x : Fin n → ℂ) + v) := by
    intro v hv
    set z := (q x : Fin n → ℂ) + v
    have hqz := hqL z (hKU' v hv)
    have h1 : G (L z) ≤ pushF q G z := le_pushF_ennreal hfin hqz
    have h2 : ENNReal.ofReal (‖h z‖ ^ 2) = ENNReal.ofReal (Real.exp (w z)) * G (L z) := by
      simp only [G, h]
      rw [hqz, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      simp
    rw [h2]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hS z (hKU v hv))) h1
  have hI : ENNReal.ofReal (∫ v in K, ‖h ((q x : Fin n → ℂ) + v)‖ ^ 2) ≤
      ENNReal.ofReal S * eLpNorm σ 2 (wmeasX hΩ hq hsurj hne w) ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (hcK.integrableOn_compact hK)
      (Eventually.of_forall fun v => sq_nonneg _)]
    calc ∫⁻ v in K, ENNReal.ofReal (‖h ((q x : Fin n → ℂ) + v)‖ ^ 2)
        ≤ ∫⁻ v in K, ENNReal.ofReal S * pushF q G ((q x : Fin n → ℂ) + v) :=
          setLIntegral_mono' hK.isClosed.measurableSet fun v hv => hpt v hv
      _ ≤ ∫⁻ v, ENNReal.ofReal S * pushF q G ((q x : Fin n → ℂ) + v) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal S * ∫⁻ v, pushF q G ((q x : Fin n → ℂ) + v) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal S * ∫⁻ z, pushF q G z := by
          rw [lintegral_add_left_eq_self (fun z => pushF q G z) (q x : Fin n → ℂ)]
      _ = _ := by
          rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw
            (hσ.continuous hΩ hq).aestronglyMeasurable]
  have hβ : 0 ≤ ((ε ^ 2)⁻¹ * betaB) ^ n := by have := betaB_pos; positivity
  calc ENNReal.ofReal (‖σ x‖ ^ 2)
      ≤ ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n *
          ∫ v in K, ‖h ((q x : Fin n → ℂ) + v)‖ ^ 2) := ENNReal.ofReal_le_ofReal hmv
    _ = ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n) *
          ENNReal.ofReal (∫ v in K, ‖h ((q x : Fin n → ℂ) + v)‖ ^ 2) := ENNReal.ofReal_mul hβ
    _ ≤ ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n) *
          (ENNReal.ofReal S * eLpNorm σ 2 (wmeasX hΩ hq hsurj hne w) ^ 2) :=
        mul_le_mul_right hI _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hβ]

end bound

end RDom

end StableAdams.EtaleHomotopyType
