module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSum
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate

@[expose] public section

/-!
# The measure on a finite covering

Let `q : X → Ω` be a surjective covering with finite fibres over an open `Ω ⊆ ℂⁿ`. Cover `Ω` by
countably many section domains `secDom (w k)` and disjointify them to Borel pieces `B k`. Put

  `μX = ∑_{k, i ∈ q⁻¹(w k)} (secB (w k) i)_* (volume|B k)`.

**`lintegral_muX`**: `∫⁻ G ∂μX = ∫⁻ z, ∑_{q x = z} G x` for measurable `G : X → ℝ≥0∞`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Bundle
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  (hsurj : Surjective q)

include hfin in
/-- **The fibre formula on a whole section domain.** -/
lemma pushF_eq_on_secDom {E : Type*} [AddCommMonoid E] (F : X → E) (x₀ : X) {z : Fin n → ℂ}
    (hz : haveI : Nonempty (q ⁻¹' {q x₀}) := ⟨⟨x₀, rfl⟩⟩; z ∈ secDom hq (q x₀)) :
    pushF q F z = ∑ x ∈ (hfin (q x₀)).toFinset, F (sec hq x z) := by
  classical
  set w := q x₀
  haveI : Nonempty (q ⁻¹' {w}) := ⟨⟨x₀, rfl⟩⟩
  set e := trivB hq w
  obtain ⟨z', hz', rfl⟩ := hz
  rw [pushF, ← finsum_mem_coe_finset, (hfin w).coe_toFinset]
  symm
  refine finsum_mem_eq_of_bijOn (fun x => sec hq x z') ⟨?_, ?_, ?_⟩ fun x _ => rfl
  · intro x hx
    change (q (sec hq x z') : Fin n → ℂ) = z'
    rw [sec_eq_secB hq hx]
    exact q_secB hq w ⟨x, hx⟩ ⟨z', hz', rfl⟩
  · intro x hx y hy hxy
    change sec hq x z' = sec hq y z' at hxy
    rw [sec_eq_secB hq hx, sec_eq_secB hq hy, secB_of_mem hq w _ z'.2,
      secB_of_mem hq w _ z'.2] at hxy
    have h1 := e.apply_symm_apply' (x := (⟨x, hx⟩ : q ⁻¹' {w})) hz'
    have h2 := e.apply_symm_apply' (x := (⟨y, hy⟩ : q ⁻¹' {w})) hz'
    have : (⟨x, hx⟩ : q ⁻¹' {w}) = ⟨y, hy⟩ := by
      have h3 := congrArg Prod.snd (h1.symm.trans ((congrArg e hxy).trans h2))
      exact h3
    exact congrArg Subtype.val this
  · intro y hy
    have hyq : q y = z' := Subtype.ext hy
    have hys : y ∈ e.source := e.mem_source.2 (hyq ▸ hz')
    refine ⟨(e y).2.1, (e y).2.2, ?_⟩
    change sec hq (e y).2.1 z' = y
    rw [sec_eq_secB hq (e y).2.2, secB_of_mem hq w _ z'.2]
    change e.toPartialEquiv.symm (z', (e y).2) = y
    have := e.symm_apply_mk_proj hys
    rwa [hyq] at this

include hfin in
/-- The fibre formula over a base point, as a sum over the fibre. -/
lemma pushF_eq_sum_fibre {E : Type*} [AddCommMonoid E] (F : X → E) (w : Ω)
    [Nonempty (q ⁻¹' {w})] [Fintype (q ⁻¹' {w})] {z : Fin n → ℂ} (hz : z ∈ secDom hq w) :
    pushF q F z = ∑ i : q ⁻¹' {w}, F (secB hq w i z) := by
  classical
  obtain ⟨⟨x₀, hx₀⟩⟩ := ‹Nonempty (q ⁻¹' {w})›
  have hx₀' : q x₀ = w := hx₀
  subst hx₀'
  rw [pushF_eq_on_secDom hq hfin F x₀ hz]
  rw [Finset.sum_subtype (hfin (q x₀)).toFinset (p := fun x => q x = q x₀)
    (fun x => (hfin (q x₀)).mem_toFinset)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sec_eq_secB hq i.2]
  rfl

/-- A chosen preimage of a base point. -/
def pre (hsurj : Surjective q) (w : Ω) : X := (hsurj w).choose

lemma q_pre (w : Ω) : q (pre hsurj w) = w := (hsurj w).choose_spec

include hsurj in
lemma nonempty_fibre (w : Ω) : Nonempty (q ⁻¹' {w}) := ⟨⟨pre hsurj w, q_pre hsurj w⟩⟩

/-- The section domain over `w`. -/
def sd (w : Ω) : Set (Fin n → ℂ) :=
  haveI := nonempty_fibre hsurj w
  secDom hq w

include hΩ in
lemma isOpen_sd (w : Ω) : IsOpen (sd hq hsurj w) :=
  haveI := nonempty_fibre hsurj w
  isOpen_secDom hΩ hq w

lemma mem_sd (w : Ω) : (w : Fin n → ℂ) ∈ sd hq hsurj w :=
  haveI := nonempty_fibre hsurj w
  mem_secDom hq w

include hΩ in
/-- **A countable cover of `Ω` by section domains.** -/
lemma exists_countable_sd_cover (hne : Ω.Nonempty) :
    ∃ w : ℕ → Ω, Ω ⊆ ⋃ k, sd hq hsurj (w k) := by
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun w : Ω => sd hq hsurj w)
    fun w => isOpen_sd hΩ hq hsurj w
  have hsub : Ω ⊆ ⋃ w ∈ T, sd hq hsurj w := by
    rw [hTU]
    intro z hz
    exact mem_iUnion.2 ⟨⟨z, hz⟩, mem_sd hq hsurj ⟨z, hz⟩⟩
  have hTne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.1 (hsub hz)
    exact ⟨w, hw⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hsub hz)
  rw [hf] at hw
  obtain ⟨k, rfl⟩ := hw
  exact mem_iUnion.2 ⟨k, hzw⟩

section measure

variable [MeasurableSpace X] [BorelSpace X] (hne : Ω.Nonempty)

/-- The chosen countable family of base points. -/
def bpt : ℕ → Ω := (exists_countable_sd_cover hΩ hq hsurj hne).choose

lemma bpt_cover : Ω ⊆ ⋃ k, sd hq hsurj (bpt hΩ hq hsurj hne k) :=
  (exists_countable_sd_cover hΩ hq hsurj hne).choose_spec

/-- The disjointified sheet domains. -/
def piece (k : ℕ) : Set (Fin n → ℂ) :=
  disjointed (fun k => sd hq hsurj (bpt hΩ hq hsurj hne k)) k

lemma measurableSet_piece (k : ℕ) : MeasurableSet (piece hΩ hq hsurj hne k) :=
  MeasurableSet.disjointed (fun k => (isOpen_sd hΩ hq hsurj _).measurableSet) k

lemma piece_subset (k : ℕ) : piece hΩ hq hsurj hne k ⊆ sd hq hsurj (bpt hΩ hq hsurj hne k) :=
  disjointed_subset _ k

lemma iUnion_piece : ⋃ k, piece hΩ hq hsurj hne k = Ω := by
  have e : (⋃ k, piece hΩ hq hsurj hne k) =
      ⋃ k, disjointed (fun k => sd hq hsurj (bpt hΩ hq hsurj hne k)) k := rfl
  rw [e, iUnion_disjointed]
  refine subset_antisymm (iUnion_subset fun k => ?_) (bpt_cover hΩ hq hsurj hne)
  haveI := nonempty_fibre hsurj (bpt hΩ hq hsurj hne k)
  exact secDom_subset hq _

/-- **The measure on `X`.** -/
def muX : Measure X :=
  Measure.sum fun p : Σ k : ℕ, q ⁻¹' {bpt hΩ hq hsurj hne k} =>
    Measure.map (secB hq (bpt hΩ hq hsurj hne p.1) p.2)
      (volume.restrict (piece hΩ hq hsurj hne p.1))

include hfin in
/-- **Integration on `X` is integration of fibre sums.** -/
theorem lintegral_muX {G : X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂muX hΩ hq hsurj hne = ∫⁻ z, pushF q G z := by
  classical
  set w := bpt hΩ hq hsurj hne
  set B := piece hΩ hq hsurj hne
  rw [muX, lintegral_sum_measure, ENNReal.tsum_sigma']
  have hstep : ∀ k, ∑' i : q ⁻¹' {w k}, ∫⁻ x, G x ∂Measure.map (secB hq (w k) i)
      (volume.restrict (B k)) = ∫⁻ z in B k, pushF q G z := by
    intro k
    haveI := nonempty_fibre hsurj (w k)
    haveI : Fintype (q ⁻¹' {w k}) := (hfin (w k)).fintype
    have hm : ∀ i : q ⁻¹' {w k}, AEMeasurable (secB hq (w k) i) (volume.restrict (B k)) :=
      fun i => ((continuousOn_secB hΩ hq (w k) i).mono (piece_subset hΩ hq hsurj hne k)
        |>.aemeasurable (measurableSet_piece hΩ hq hsurj hne k))
    simp_rw [fun i => lintegral_map' hG.aemeasurable (hm i)]
    rw [tsum_fintype, ← lintegral_finsetSum' Finset.univ
      (f := fun i z => G (secB hq (w k) i z)) fun i _ => hG.comp_aemeasurable (hm i)]
    refine setLIntegral_congr_fun (measurableSet_piece hΩ hq hsurj hne k) fun z hz => ?_
    exact (pushF_eq_sum_fibre hq hfin G (w k) (piece_subset hΩ hq hsurj hne k hz)).symm
  change ∑' k, ∑' i : q ⁻¹' {w k}, ∫⁻ x, G x ∂Measure.map (secB hq (w k) i)
      (volume.restrict (B k)) = _
  rw [tsum_congr hstep]
  rw [← lintegral_iUnion (measurableSet_piece hΩ hq hsurj hne)
    (disjoint_disjointed _), iUnion_piece]
  refine setLIntegral_eq_of_support_subset fun z hz => ?_
  by_contra hzΩ
  exact hz (pushF_eq_zero fun x hx => absurd (hx ▸ (q x).2) hzΩ)

end measure

section bochner

variable [MeasurableSpace X] [BorelSpace X] (hne : Ω.Nonempty)

include hΩ hq hfin hsurj hne in
lemma aemeasurable_pushF {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {G : X → E} (hG : Measurable G) : AEMeasurable (pushF q G) volume := by
  classical
  have hU : (Ω ∪ Ωᶜ : Set (Fin n → ℂ)) = univ := union_compl_self Ω
  rw [← Measure.restrict_univ (μ := volume), ← hU, aemeasurable_union_iff]
  refine ⟨?_, ?_⟩
  · have hres : volume.restrict Ω = volume.restrict (⋃ k, piece hΩ hq hsurj hne k) := by
      rw [iUnion_piece]
    rw [hres, aemeasurable_iUnion_iff]
    intro k
    set w := bpt hΩ hq hsurj hne k
    haveI := nonempty_fibre hsurj w
    haveI : Fintype (q ⁻¹' {w}) := (hfin w).fintype
    have hm : ∀ i : q ⁻¹' {w}, AEMeasurable (secB hq w i)
        (volume.restrict (piece hΩ hq hsurj hne k)) :=
      fun i => ((continuousOn_secB hΩ hq w i).mono (piece_subset hΩ hq hsurj hne k)
        |>.aemeasurable (measurableSet_piece hΩ hq hsurj hne k))
    refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      hG.comp_aemeasurable (hm i)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_piece hΩ hq hsurj hne k)] with z hz
    exact (pushF_eq_sum_fibre hq hfin G w (piece_subset hΩ hq hsurj hne k hz)).symm
  · refine (aemeasurable_const (b := (0 : E))).congr ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet.compl] with z hz
    exact (pushF_eq_zero fun x hx => absurd (hx ▸ (q x).2) hz).symm

include hfin in
/-- **Null sets of `μX` have almost all fibres disjoint from them.** -/
lemma ae_fibre_notMem {N : Set X} (hN : muX hΩ hq hsurj hne N = 0) :
    ∀ᵐ z ∂volume, ∀ x, (q x : Fin n → ℂ) = z → x ∉ N := by
  classical
  set M := toMeasurable (muX hΩ hq hsurj hne) N
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : muX hΩ hq hsurj hne M = 0 := by rw [measure_toMeasurable]; exact hN
  have hG : Measurable (M.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hMm
  have h1 := lintegral_muX hΩ hq hfin hsurj hne hG
  rw [lintegral_indicator_one hMm, hM0] at h1
  have h2 := (lintegral_eq_zero_iff' (aemeasurable_pushF hΩ hq hfin hsurj hne hG)).1 h1.symm
  filter_upwards [h2] with z hz x hx hxN
  have hxM : x ∈ M := subset_toMeasurable _ _ hxN
  have hz' : pushF q (M.indicator (1 : X → ℝ≥0∞)) z = 0 := hz
  rw [pushF, finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    Finset.sum_eq_zero_iff] at hz'
  have := hz' x ((finite_fib hfin z).mem_toFinset.2 hx)
  simp [indicator_of_mem hxM] at this

include hfin in
lemma pushF_congr_ae {E : Type*} [AddCommMonoid E] {F F' : X → E}
    (h : F =ᵐ[muX hΩ hq hsurj hne] F') : pushF q F =ᵐ[volume] pushF q F' := by
  have hN : muX hΩ hq hsurj hne {x | F x ≠ F' x} = 0 := h
  filter_upwards [ae_fibre_notMem hΩ hq hfin hsurj hne hN] with z hz
  refine finsum_mem_congr rfl fun x hx => ?_
  have := hz x hx
  simpa using this

include hfin in
lemma lintegral_muX' {G : X → ℝ≥0∞} (hG : AEMeasurable G (muX hΩ hq hsurj hne)) :
    ∫⁻ x, G x ∂muX hΩ hq hsurj hne = ∫⁻ z, pushF q G z := by
  rw [lintegral_congr_ae hG.ae_eq_mk, lintegral_muX hΩ hq hfin hsurj hne hG.measurable_mk]
  exact lintegral_congr_ae (pushF_congr_ae hΩ hq hfin hsurj hne hG.ae_eq_mk).symm

end bochner

section bochner2

variable [MeasurableSpace X] [BorelSpace X] (hne : Ω.Nonempty)

include hfin in
lemma enorm_pushF_le (F : X → ℂ) (z : Fin n → ℂ) :
    ‖pushF q F z‖ₑ ≤ pushF q (fun x => ‖F x‖ₑ) z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z)]
  exact enorm_sum_le _ _

include hΩ hq hfin hsurj hne in
lemma aestronglyMeasurable_pushF {F : X → ℂ} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne)) :
    AEStronglyMeasurable (pushF q F) volume := by
  have h1 := aemeasurable_pushF hΩ hq hfin hsurj hne hF.aemeasurable.measurable_mk
  exact (h1.aestronglyMeasurable).congr
    (pushF_congr_ae hΩ hq hfin hsurj hne hF.aemeasurable.ae_eq_mk).symm

include hΩ hq hfin hsurj hne in
lemma integrable_pushF_of_muX {F : X → ℂ} (hF : Integrable F (muX hΩ hq hsurj hne)) :
    Integrable (pushF q F) volume := by
  refine ⟨aestronglyMeasurable_pushF hΩ hq hfin hsurj hne hF.1, ?_⟩
  have h := lintegral_muX' hΩ hq hfin hsurj hne hF.1.enorm
  calc ∫⁻ z, ‖pushF q F z‖ₑ ≤ ∫⁻ z, pushF q (fun x => ‖F x‖ₑ) z :=
        lintegral_mono fun z => enorm_pushF_le hfin F z
    _ = ∫⁻ x, ‖F x‖ₑ ∂muX hΩ hq hsurj hne := h.symm
    _ < ⊤ := hF.2

include hfin in
lemma ofReal_pushF {F : X → ℝ} (hF : ∀ x, 0 ≤ F x) (z : Fin n → ℂ) :
    ENNReal.ofReal (pushF q F z) = pushF q (fun x => ENNReal.ofReal (F x)) z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    ENNReal.ofReal_sum_of_nonneg fun x _ => hF x]

include hΩ hq hfin hsurj hne in
lemma integral_muX_nonneg {g : X → ℝ} (hg : Integrable g (muX hΩ hq hsurj hne))
    (hg0 : ∀ x, 0 ≤ g x) : ∫ x, g x ∂muX hΩ hq hsurj hne = ∫ z, pushF q g z := by
  have hgC : Integrable (fun x => (g x : ℂ)) (muX hΩ hq hsurj hne) := hg.ofReal
  have hpi : Integrable (pushF q g) volume := by
    have := (integrable_pushF_of_muX hΩ hq hfin hsurj hne hgC).re
    refine this.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [RCLike.re_to_complex, re_pushF hfin]
    simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
      pushF_nonneg hfin hg0 z) hpi.1]
  congr 1
  rw [lintegral_muX' hΩ hq hfin hsurj hne hg.1.aemeasurable.ennreal_ofReal]
  exact lintegral_congr fun z => (ofReal_pushF hfin hg0 z).symm

include hΩ hq hfin hsurj hne in
/-- **Integration on `X` is integration of fibre sums** (real functions). -/
lemma integral_muX_real {f : X → ℝ} (hf : Integrable f (muX hΩ hq hsurj hne)) :
    ∫ x, f x ∂muX hΩ hq hsurj hne = ∫ z, pushF q f z := by
  have hp := hf.pos_part
  have hn := hf.neg_part
  have e : f = fun x => max (f x) 0 - max (-f x) 0 := by
    funext x; rcases le_total 0 (f x) with h | h
    · simp [h]
    · simp [h]
  have hpp : ∫ x, max (f x) 0 ∂muX hΩ hq hsurj hne = ∫ z, pushF q (fun x => max (f x) 0) z :=
    integral_muX_nonneg hΩ hq hfin hsurj hne hp fun x => le_max_right _ _
  have hnn : ∫ x, max (-f x) 0 ∂muX hΩ hq hsurj hne = ∫ z, pushF q (fun x => max (-f x) 0) z :=
    integral_muX_nonneg hΩ hq hfin hsurj hne hn fun x => le_max_right _ _
  have hip : Integrable (pushF q fun x => max (f x) 0) volume := by
    have := (integrable_pushF_of_muX hΩ hq hfin hsurj hne hp.ofReal).re
    refine this.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [RCLike.re_to_complex, re_pushF hfin]
    simp
  have hin : Integrable (pushF q fun x => max (-f x) 0) volume := by
    have := (integrable_pushF_of_muX hΩ hq hfin hsurj hne hn.ofReal).re
    refine this.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [RCLike.re_to_complex, re_pushF hfin]
    simp
  conv_lhs => rw [e]
  rw [integral_sub hp hn, hpp, hnn, ← integral_sub hip hin]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← pushF_sub_real hfin]
  congr 1
  exact e.symm

include hfin in
lemma im_pushF (F : X → ℂ) (z : Fin n → ℂ) :
    (pushF q F z).im = pushF q (fun x => (F x).im) z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Complex.im_sum]

include hΩ hq hfin hsurj hne in
/-- **Integration on `X` is integration of fibre sums.** -/
theorem integral_muX {f : X → ℂ} (hf : Integrable f (muX hΩ hq hsurj hne)) :
    ∫ x, f x ∂muX hΩ hq hsurj hne = ∫ z, pushF q f z := by
  have hpi := integrable_pushF_of_muX hΩ hq hfin hsurj hne hf
  have hfre : Integrable (fun x => (f x).re) (muX hΩ hq hsurj hne) := hf.re
  have hfim : Integrable (fun x => (f x).im) (muX hΩ hq hsurj hne) := hf.im
  have h1 := integral_re hf
  have h2 := integral_re hpi
  have h3 := integral_im hf
  have h4 := integral_im hpi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2 h3 h4
  apply Complex.ext
  · rw [← h1, ← h2, integral_muX_real hΩ hq hfin hsurj hne hfre]
    exact integral_congr_ae (Eventually.of_forall fun z => (re_pushF hfin f z).symm)
  · rw [← h3, ← h4, integral_muX_real hΩ hq hfin hsurj hne hfim]
    exact integral_congr_ae (Eventually.of_forall fun z => (im_pushF hfin f z).symm)

end bochner2

end RDom

end StableAdams.EtaleHomotopyType
