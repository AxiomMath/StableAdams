module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimateNorm
import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.WeaklyHolomorphic

@[expose] public section

/-!
# Weyl's lemma on a finite covering

* `HoloX hq F`: `F` is holomorphic on every sheet.
* `weylX`: if `σ ∈ L²(X, e^{-w∘q})` is weakly holomorphic, i.e. `∫ σ ∂̄ⱼG = 0` for all test
  functions `G` on `X`, then `σ` agrees `μX`-a.e. with a function holomorphic on every sheet.

The proof applies `SCV.exists_holomorphic_of_weakHol` on each section domain. Representatives agree
where sections agree (`sec_eq_near`), and the a.e. statement is checked sheet by sheet against the
definition of `μX`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

/-- The section domain at `x`. -/
def secDomX (x : X) : Set (Fin n → ℂ) :=
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  secDom hq (q x)

include hΩ in
lemma isOpen_secDomX (x : X) : IsOpen (secDomX hq x) :=
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  isOpen_secDom hΩ hq (q x)

lemma q_sec_of_mem {x : X} {z : Fin n → ℂ} (hz : z ∈ secDomX hq x) :
    ((q (sec hq x z) : Ω) : Fin n → ℂ) = z :=
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  q_secB hq (q x) ⟨x, rfl⟩ hz

include hΩ in
/-- Sections through a point of a sheet agree with the sheet near that point. -/
lemma sec_eq_near (x : X) {z : Fin n → ℂ} (hz : z ∈ secDomX hq x) :
    ∀ᶠ z' in 𝓝 z, sec hq (sec hq x z) z' = sec hq x z' := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  set y := sec hq x z
  have hqy : ((q y : Ω) : Fin n → ℂ) = z := q_sec_of_mem hq hz
  obtain ⟨φ, hyφ, hqφ⟩ := hq.isLocalHomeomorph y
  have hsrc : φ.source ∈ 𝓝 y := φ.open_source.mem_nhds hyφ
  have h1 : ∀ᶠ z' in 𝓝 z, sec hq y z' ∈ φ.source := by
    have := (continuousAt_sec hΩ hq y).eventually (by rw [sec_self]; exact hsrc)
    rwa [hqy] at this
  have h2 : ∀ᶠ z' in 𝓝 z, sec hq x z' ∈ φ.source :=
    (continuousAt_sec_of_mem hΩ hq x hz).eventually hsrc
  have h3 : ∀ᶠ z' in 𝓝 z, ((q (sec hq y z') : Ω) : Fin n → ℂ) = z' := by
    have := q_sec_eventually hΩ hq y
    rwa [hqy] at this
  have h4 : ∀ᶠ z' in 𝓝 z, ((q (sec hq x z') : Ω) : Fin n → ℂ) = z' := by
    filter_upwards [(isOpen_secDomX hΩ hq x).mem_nhds hz] with z' hz'
    exact q_sec_of_mem hq hz'
  filter_upwards [h1, h2, h3, h4] with z' hz1 hz2 hz3 hz4
  refine φ.injOn hz1 hz2 ?_
  rw [← hqφ]
  exact Subtype.ext (hz3.trans hz4.symm)

/-- Functions holomorphic on every sheet. -/
def HoloX (F : X → ℂ) : Prop :=
  ∀ x, DifferentiableOn ℂ (lift hq F x) (secDomX hq x)

include hΩ in
lemma HoloX.continuous {F : X → ℂ} (hF : HoloX hq F) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have h1 : (fun y => lift hq F x (q y : Fin n → ℂ)) =ᶠ[𝓝 x] F := by
    filter_upwards [sec_apply_eventually hq x] with y hy
    simp only [lift, hy.2]
  refine ContinuousAt.congr ?_ h1
  have hc : ContinuousAt (lift hq F x) (q x : Fin n → ℂ) :=
    ((hF x).differentiableAt ((isOpen_secDomX hΩ hq x).mem_nhds (mem_secDom hq (q x)))).continuousAt
  exact ContinuousAt.comp (f := fun y : X => (q y : Fin n → ℂ)) hc
    (continuous_subtype_val.comp hq.continuous).continuousAt

variable (hfin : ∀ w, (q ⁻¹' {w}).Finite) [MeasurableSpace X] [BorelSpace X]
  (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin in
/-- **Chart pieces of a weakly holomorphic function are weakly holomorphic.** -/
lemma weakHol_lift {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {σ : X → ℂ}
    (hσ : MemLp σ 2 (wmeasX hΩ hq hsurj hne w))
    (hweak : ∀ j G, NiceX hq G → ∫ z, pushF q (fun y => σ y * dbarX hq j G y) z = 0)
    (x : X) : WeakHol (secDomX hq x) (lift hq σ x) := by
  classical
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have hW : IsOpen (secDomX hq x) := isOpen_secDomX hΩ hq x
  have hWs : secDomX hq x ⊆ secDom hq (q x) := subset_rfl
  refine ⟨(locallyIntegrableOn_iff hW.isLocallyClosed).2 fun K hKW hK => ?_, fun j φ hφ hφc hφW => ?_⟩
  · -- local integrability
    have hSc : IsCompact (sec hq x '' K) :=
      hK.image_of_continuousOn ((continuousOn_sec hΩ hq x).mono hKW)
    set F : X → ℂ := (sec hq x '' K).indicator σ
    have hFw : MemLp F 2 (wmeasX hΩ hq hsurj hne w) :=
      hσ.indicator hSc.isClosed.measurableSet.nullMeasurableSet
    have hFm : MemLp F 2 (muX hΩ hq hsurj hne) :=
      memLp_muX_of_wmeasX hΩ hq hfin hsurj hne hw hFw hSc fun y hy =>
        indicator_of_notMem hy σ
    have hFs : ∀ y, F y ≠ 0 → y ∈ sec hq x '' K := fun y hy => by
      by_contra h; exact hy (indicator_of_notMem h σ)
    have hP := memLp_piece hΩ hq hfin hsurj hne hWs hK hKW hFm hFs
    have hFsh : ∀ y ∉ sheet hq x (secDomX hq x), F y = 0 := fun y hy =>
      indicator_of_notMem (fun h => hy (image_mono hKW h)) σ
    have hint : IntegrableOn (pushF q F) K :=
      haveI : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      (hP.restrict K).integrable (by norm_num)
    refine hint.congr_fun (fun z hz => ?_) hK.measurableSet
    rw [pushF_of_sheet hq hfin hWs hFsh, indicator_of_mem (hKW hz)]
    simp only [F, lift]
    exact indicator_of_mem (mem_image_of_mem _ hz) σ
  · -- the weak equation
    have hGt : IsTest φ := ⟨hφ, hφc⟩
    have hG := niceX_lb hΩ hq hW hWs hφW hGt
    have h0 := hweak j _ hG
    have e : ∀ z, pushF q (fun y => σ y * dbarX hq j (lb hq x (secDomX hq x) φ) y) z =
        lift hq σ x z * SCV.dbarJ j φ z := by
      intro z
      have hFsh : ∀ y ∉ sheet hq x (secDomX hq x),
          σ y * dbarX hq j (lb hq x (secDomX hq x) φ) y = 0 := fun y hy => by
        rw [dbarX_lb hΩ hq hW hWs hφW j y, lb_of_notMem hq hy, mul_zero]
      rw [pushF_of_sheet hq hfin hWs hFsh]
      by_cases hz : z ∈ secDomX hq x
      · rw [indicator_of_mem hz, dbarX_lb hΩ hq hW hWs hφW j,
          lb_of_mem hq (mem_image_of_mem _ hz), q_sec_of_mem hq hz]
        rfl
      · rw [indicator_of_notMem hz,
          dbarJ_of_notMem_tsupport j fun h => hz (hφW h), mul_zero]
    simp_rw [e] at h0
    exact h0

include hΩ hfin in
/-- **Weyl's lemma on `X`.** -/
theorem weylX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {σ : X → ℂ}
    (hσ : MemLp σ 2 (wmeasX hΩ hq hsurj hne w))
    (hweak : ∀ j G, NiceX hq G → ∫ z, pushF q (fun y => σ y * dbarX hq j G y) z = 0) :
    ∃ σ' : X → ℂ, HoloX hq σ' ∧ σ =ᵐ[muX hΩ hq hsurj hne] σ' := by
  classical
  have hF : ∀ x : X, ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (secDomX hq x) ∧
      ∀ᵐ z ∂volume, z ∈ secDomX hq x → lift hq σ x z = F z := fun x =>
    exists_holomorphic_of_weakHol (isOpen_secDomX hΩ hq x)
      (weakHol_lift hΩ hq hfin hsurj hne hw hσ hweak x)
  choose F hFd hFa using hF
  set σ' : X → ℂ := fun y => F y (q y)
  -- representatives agree along sheets
  have hrep : ∀ x, ∀ z ∈ secDomX hq x, σ' (sec hq x z) = F x z := by
    intro x z hz
    set y := sec hq x z
    have hqy : ((q y : Ω) : Fin n → ℂ) = z := q_sec_of_mem hq hz
    change F y (q y) = F x z
    rw [hqy]
    have hyz : z ∈ secDomX hq y := by
      haveI : Nonempty (q ⁻¹' {q y}) := ⟨⟨y, rfl⟩⟩
      rw [← hqy]; exact mem_secDom hq (q y)
    obtain ⟨B, hBn, hBo, hzB⟩ : ∃ B, (∀ z' ∈ B, z' ∈ secDomX hq x ∧ z' ∈ secDomX hq y ∧
        sec hq y z' = sec hq x z') ∧ IsOpen B ∧ z ∈ B := by
      have hev : ∀ᶠ z' in 𝓝 z, z' ∈ secDomX hq x ∧ z' ∈ secDomX hq y ∧
          sec hq y z' = sec hq x z' :=
        ((isOpen_secDomX hΩ hq x).eventually_mem hz).and
          (((isOpen_secDomX hΩ hq y).eventually_mem hyz).and (sec_eq_near hΩ hq x hz))
      obtain ⟨B, hB, hBo, hzB⟩ := mem_nhds_iff.1 hev
      exact ⟨B, hB, hBo, hzB⟩
    have hae : F y =ᵐ[volume.restrict B] F x := by
      rw [EventuallyEq, ae_restrict_iff' hBo.measurableSet]
      filter_upwards [hFa x, hFa y] with z' h1 h2 hz'
      obtain ⟨hx', hy', he⟩ := hBn z' hz'
      rw [← h2 hy', ← h1 hx']
      simp only [lift, he]
    exact Measure.eqOn_open_of_ae_eq hae hBo
      ((hFd y).continuousOn.mono fun z' hz' => (hBn z' hz').2.1)
      ((hFd x).continuousOn.mono fun z' hz' => (hBn z' hz').1) hzB
  have hholo : HoloX hq σ' := fun x =>
    (hFd x).congr fun z hz => hrep x z hz
  refine ⟨σ', hholo, ?_⟩
  -- a measurable representative
  have hac := muX_ac_wmeasX hΩ hq hsurj hne hw
  set σm := hσ.aestronglyMeasurable.mk σ
  have hσm : σ =ᵐ[muX hΩ hq hsurj hne] σm := hac.ae_le hσ.aestronglyMeasurable.ae_eq_mk
  have hσmm : Measurable σm := hσ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hσ'm : Measurable σ' := (hholo.continuous hΩ hq).measurable
  refine hσm.trans ?_
  set w' := bpt hΩ hq hsurj hne
  haveI : ∀ k, Countable (q ⁻¹' {w' k}) := fun k => (hfin (w' k)).to_subtype.to_countable
  have hset : MeasurableSet {y | σm y = σ' y} := measurableSet_eq_fun hσmm hσ'm
  change ∀ᵐ y ∂(Measure.sum fun p : Σ k : ℕ, q ⁻¹' {w' k} =>
    Measure.map (secB hq (w' p.1) p.2) (volume.restrict (piece hΩ hq hsurj hne p.1))),
      σm y = σ' y
  rw [Measure.ae_sum_iff' hset]
  rintro ⟨k, i⟩
  haveI := nonempty_fibre hsurj (w' k)
  have hm : AEMeasurable (secB hq (w' k) i) (volume.restrict (piece hΩ hq hsurj hne k)) :=
    ((continuousOn_secB hΩ hq (w' k) i).mono (piece_subset hΩ hq hsurj hne k)).aemeasurable
      (measurableSet_piece hΩ hq hsurj hne k)
  rw [ae_map_iff hm hset]
  -- the component of `σ = σm`
  have h1 : ∀ᵐ z ∂volume.restrict (piece hΩ hq hsurj hne k),
      σ (secB hq (w' k) i z) = σm (secB hq (w' k) i z) := by
    have hle : Measure.map (secB hq (w' k) i) (volume.restrict (piece hΩ hq hsurj hne k)) ≪
        muX hΩ hq hsurj hne :=
      (Measure.le_sum (fun p : Σ k : ℕ, q ⁻¹' {w' k} =>
        Measure.map (secB hq (w' p.1) p.2)
          (volume.restrict (piece hΩ hq hsurj hne p.1))) ⟨k, i⟩).absolutelyContinuous
    exact ae_of_ae_map hm (hle.ae_le hσm)
  set x : X := i.1
  have hxw : q x = w' k := i.2
  have hsec : sec hq x = secB hq (w' k) i := sec_eq_secB hq hxw
  have hdom : ∀ (w₀ : Ω) (hw₀ : q x = w₀) [Nonempty (q ⁻¹' {w₀})],
      secDom hq w₀ = secDomX hq x := by
    rintro w₀ rfl _; rfl
  have hpiece : piece hΩ hq hsurj hne k ⊆ secDomX hq x := by
    rw [← hdom (w' k) hxw]; exact piece_subset hΩ hq hsurj hne k
  have h2 : ∀ᵐ z ∂volume.restrict (piece hΩ hq hsurj hne k),
      σ (sec hq x z) = F x z := by
    rw [ae_restrict_iff' (measurableSet_piece hΩ hq hsurj hne k)]
    filter_upwards [hFa x] with z hz hzp
    exact hz (hpiece hzp)
  rw [ae_restrict_iff' (measurableSet_piece hΩ hq hsurj hne k)] at h1 h2 ⊢
  filter_upwards [h1, h2] with z hz1 hz2 hzp
  have e1 := hz1 hzp
  have e2 := hz2 hzp
  rw [← hsec] at e1 ⊢
  rw [← e1, e2, hrep x z (hpiece hzp)]

end RDom

end StableAdams.EtaleHomotopyType
