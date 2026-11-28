module

public import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.L2Cochains
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.RiemannSurface.DiscAtlas
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.FiniteCodimension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finiteness of holomorphic `H¹` on a disc atlas (Forster, Thm. 14.9)

Let `e i` (`i` in a finite type) be charts of a one-dimensional complex manifold `X` (Hausdorff), in
the maximal atlas, with `ball 0 1 ⊆ (e i).target`, whose quarter discs `Dsc e (1/4) i` cover `X`.

* `Gr e`: the closed (`isClosed_Gr`) graph subspace of pairs `(η|_{¼}, δη)` with `η` holomorphic on the
  half discs and `δη` an `L²` cocycle;
* `exists_L2_rep`: (Leray, to the unit discs) every holomorphic cocycle on the half discs is
  cohomologous to the restriction of an `L²` cocycle on the `¾` discs;
* **`finite_H1_disc_cover`**: holomorphic Čech `H¹` of the half-disc cover is finite dimensional:
  there are finitely many holomorphic cocycles `b m` such that every holomorphic cocycle is, modulo a
  holomorphic coboundary, a linear combination of them.

The proof is Schwartz's lemma (`cofg_range_of_compact_add_surj`) applied to the compact restriction
`Z¹_{L²}(¾) → Z¹_{L²}(½)` and the coboundary map from `Gr`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
variable {ι : Type} [Fintype ι] {e : ι → OpenPartialHomeomorph X ℂ}

lemma mdiffOn_comp_chart {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {S : Set X} (hS : S ⊆ e.source) {F : ℂ → ℂ} {U : Set ℂ} (hF : DifferentiableOn ℂ F U)
    (hSU : e '' S ⊆ U) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F ∘ e) S := by
  refine (mdiffOn_iff_chart he hS).2 ((hF.mono hSU).congr ?_)
  rintro _ ⟨x, hx, rfl⟩
  simp [e.left_inv (hS hx)]

lemma mdiffOn_cf (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {ρ : ℝ} (c : C1 e ρ) (j k : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (cf e c j k) (Dsc e ρ j ∩ Dsc e ρ k) :=
  mdiffOn_comp_chart (he j) (inter_subset_left.trans (Dsc_subset_source e ρ j))
    (differentiableOn_bergRep _) subset_rfl

variable (ι) in
/-- `L²` 0-cochains on the quarter discs, in their own charts. -/
abbrev C0q : Type := PiLp 2 fun _ : ι => berg (ball (0 : ℂ) (1 / 4))

instance completeSpace_berg_ball (r : ℝ) : CompleteSpace (berg (ball (0 : ℂ) r)) :=
  (isClosed_berg isOpen_ball).completeSpace_coe

instance innerProductSpace_C0 : InnerProductSpace ℂ (C0q ι) := PiLp.innerProductSpace _

variable (e) in
/-- The ambient Hilbert space of pairs (0-cochain on quarter discs, 1-cochain on half discs). -/
abbrev AmbQ : Type := WithLp 2 (C0q ι × C1 e (1 / 2))

instance innerProductSpace_Amb : InnerProductSpace ℂ (AmbQ e) := WithLp.instProdInnerProductSpace

lemma mdiffOn_c0 (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (a : C0q ι) (k : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (bergRep (a k) ∘ e k) (Dsc e (1 / 4) k) :=
  mdiffOn_comp_chart (he k) (Dsc_subset_source e _ k) (differentiableOn_bergRep _)
    (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)

variable (e) in
/-- The graph condition: `a = η|_{¼}` and `c = δη` for a holomorphic `η` on the half discs. -/
def IsGr (a : C0q ι) (c : C1 e (1 / 2)) : Prop :=
  ∃ η : ι → X → ℂ, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η k) (Dsc e (1 / 2) k)) ∧
    (∀ k, ∀ x ∈ Dsc e (1 / 4) k, bergRep (a k) (e k x) = η k x) ∧
    ∀ j k, ∀ x ∈ Dsc e (1 / 2) j ∩ Dsc e (1 / 2) k, cf e c j k x = η k x - η j x

variable (e) in
/-- **The graph subspace.** -/
def Gr : Submodule ℂ (AmbQ e) where
  carrier := {q | IsGr e (WithLp.ofLp q).1 (WithLp.ofLp q).2}
  zero_mem' := by
    refine ⟨fun _ => 0, fun k => mdifferentiableOn_const, fun k x hx => ?_, fun j k x hx => ?_⟩
    · simp only [WithLp.ofLp_zero, Prod.fst_zero, PiLp.zero_apply]
      exact bergRep_zero' isOpen_ball hx.2
    · simp only [WithLp.ofLp_zero, Prod.snd_zero, sub_self]
      exact cf_zero hx
  add_mem' := by
    rintro q q' ⟨η, hηd, hηa, hηc⟩ ⟨η', hηd', hηa', hηc'⟩
    refine ⟨fun k => η k + η' k, fun k => (hηd k).add (hηd' k), fun k x hx => ?_, fun j k x hx => ?_⟩
    · simp only [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply]
      rw [bergRep_add isOpen_ball _ _ (mem_preimage.1 hx.2), Pi.add_apply, hηa k x hx, hηa' k x hx]
      rfl
    · simp only [WithLp.ofLp_add, Prod.snd_add]
      rw [cf_add _ _ hx, hηc j k x hx, hηc' j k x hx]
      simp only [Pi.add_apply]
      ring
  smul_mem' := by
    rintro t q ⟨η, hηd, hηa, hηc⟩
    refine ⟨fun k => t • η k, fun k => (hηd k).const_smul t, fun k x hx => ?_, fun j k x hx => ?_⟩
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply]
      rw [bergRep_smul isOpen_ball _ _ (mem_preimage.1 hx.2), Pi.smul_apply, hηa k x hx, Pi.smul_apply]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd]
      rw [cf_smul _ _ hx, hηc j k x hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring

omit [IsManifold 𝓘(ℂ) 1 X] [Fintype ι] in
lemma tendsto_c0 {as : ℕ → C0q ι} {a : C0q ι} (hlim : Tendsto as atTop (𝓝 a)) {k : ι} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (1 / 4)) : Tendsto (fun n => bergRep (as n k) w) atTop (𝓝 (bergRep (a k) w)) := by
  have hp : Tendsto (fun n => as n k) atTop (𝓝 (a k)) :=
    ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => berg (ball (0 : ℂ) (1 / 4))) k).continuous.tendsto a).comp hlim
  exact tendsto_bergRep isOpen_ball hp hw

/-- **The graph subspace is closed.** -/
theorem isClosed_Gr (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hcov : ∀ x, ∃ i, x ∈ Dsc e (1 / 4) i) : IsClosed (Gr e : Set (AmbQ e)) := by
  refine IsSeqClosed.isClosed fun qs q hqs hlim => ?_
  have hcont : Continuous fun q : AmbQ e => WithLp.ofLp q :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (C0q ι) (C1 e (1 / 2))).continuous
  have hA : Tendsto (fun n => (WithLp.ofLp (qs n)).1) atTop (𝓝 (WithLp.ofLp q).1) :=
    ((continuous_fst.comp hcont).tendsto q).comp hlim
  have hC : Tendsto (fun n => (WithLp.ofLp (qs n)).2) atTop (𝓝 (WithLp.ofLp q).2) :=
    ((continuous_snd.comp hcont).tendsto q).comp hlim
  set a := (WithLp.ofLp q).1
  set c := (WithLp.ofLp q).2
  choose η hηd hηa hηc using hqs
  choose lx hlx using hcov
  have h14 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  let L : ι → ι → X → ℂ := fun l k y => bergRep (a l) (e l y) + cf e c l k y
  have key1 : ∀ k l y, y ∈ Dsc e (1 / 2) k → y ∈ Dsc e (1 / 4) l →
      Tendsto (fun n => η n k y) atTop (𝓝 (L l k y)) := fun k l y hk hl => by
    have hy : y ∈ Dsc e (1 / 2) l ∩ Dsc e (1 / 2) k := ⟨Dsc_mono e h14 l hl, hk⟩
    refine ((tendsto_c0 hA hl.2).add (tendsto_cf hC hy)).congr fun n => ?_
    have h1 := hηc n l k y hy
    have h2 := hηa n l y hl
    linear_combination h2 + h1
  let ηl : ι → X → ℂ := fun k y => L (lx y) k y
  have key2 : ∀ k y, y ∈ Dsc e (1 / 2) k → Tendsto (fun n => η n k y) atTop (𝓝 (ηl k y)) :=
    fun k y hk => key1 k (lx y) y hk (hlx y)
  have key3 : ∀ k l y, y ∈ Dsc e (1 / 2) k → y ∈ Dsc e (1 / 4) l → ηl k y = L l k y :=
    fun k l y hk hl => tendsto_nhds_unique (key2 k y hk) (key1 k l y hk hl)
  refine ⟨ηl, fun k y hy => ?_, fun k x hx => ?_, fun j k x hx => ?_⟩
  · set l := lx y
    let N := Dsc e (1 / 2) k ∩ Dsc e (1 / 4) l
    have hNo : IsOpen N := (isOpen_Dsc e _ k).inter (isOpen_Dsc e _ l)
    have hyN : y ∈ N := ⟨hy, hlx y⟩
    have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => bergRep (a l) (e l z) + cf e c l k z) N :=
      ((mdiffOn_c0 he a l).mono inter_subset_right).add
        ((mdiffOn_cf he c l k).mono fun z hz => ⟨Dsc_mono e h14 l hz.2, hz.1⟩)
    have hgy := (hg y hyN).mdifferentiableAt (hNo.mem_nhds hyN)
    have heq : ηl k =ᶠ[𝓝 y] fun z => bergRep (a l) (e l z) + cf e c l k z :=
      Filter.eventually_of_mem (hNo.mem_nhds hyN) fun z hz => key3 k l z hz.1 hz.2
    exact (hgy.congr_of_eventuallyEq heq).mdifferentiableWithinAt
  · refine tendsto_nhds_unique (tendsto_c0 hA hx.2) ((key2 k x (Dsc_mono e h14 k hx)).congr fun n => ?_)
    exact (hηa n k x hx).symm
  · refine tendsto_nhds_unique (tendsto_cf hC hx) (((key2 k x hx.2).sub (key2 j x hx.1)).congr fun n => ?_)
    exact (hηc n j k x hx).symm

variable (e) in
/-- **The coboundary component** `AmbQ → C¹_{L²}(½)`. -/
def sndP : AmbQ e →L[ℂ] C1 e (1 / 2) :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ (C0q ι) (C1 e (1 / 2))).toContinuousLinearMap

omit [IsManifold 𝓘(ℂ) 1 X] in
lemma sndP_apply (q : AmbQ e) : sndP e q = (WithLp.ofLp q).2 := rfl

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Graph points have cocycle second components. -/
lemma sndP_mem_Z1 {q : AmbQ e} (hq : q ∈ Gr e) : sndP e q ∈ Z1 (e := e) (1 / 2) := by
  obtain ⟨η, -, -, hηc⟩ := hq
  intro j k l x hx
  rw [sndP_apply, hηc j l x ⟨hx.1.1, hx.2⟩, hηc j k x hx.1, hηc k l x ⟨hx.1.2, hx.2⟩]
  ring

section surj

variable [T2Space X] (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
  (hT : ∀ i, ball (0 : ℂ) 1 ⊆ (e i).target) (hcov : ∀ x, ∃ i, x ∈ Dsc e (1 / 4) i)
include he hT hcov

/-- **`L²` representatives** (Leray from the half discs to the unit discs). -/
theorem exists_L2_rep (ζ : ι → ι → X → ℂ) (hζ : (holoSheafM X).IsCocycle (Dsc e (1 / 2)) ζ) :
    ∃ ξ : C1 e (3 / 4), ξ ∈ Z1 (e := e) (3 / 4) ∧ ∃ η : ι → X → ℂ,
      (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η k) (Dsc e (1 / 2) k)) ∧
      ∀ j k, ∀ x ∈ Dsc e (1 / 2) j ∩ Dsc e (1 / 2) k, ζ j k x = cf e ξ j k x + η k x - η j x := by
  have h121 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h141 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hcov' : ∀ i, Dsc e 1 i ⊆ ⋃ j, Dsc e (1 / 2) j := fun i x _ => by
    obtain ⟨l, hl⟩ := hcov x
    exact mem_iUnion.2 ⟨l, Dsc_mono e h141 l hl⟩
  have hH : ∀ i, (holoSheafM X).H1Zero fun j => Dsc e 1 i ∩ Dsc e (1 / 2) j := fun i =>
    h1Zero_chart_disc (he i) (Dsc_subset_source e 1 i) one_pos (image_Dsc e (hT i)) _
      (fun j => (isOpen_Dsc e 1 i).inter (isOpen_Dsc e _ j)) (by
        ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩; exact hj.1
        · intro hx; obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov' i hx); exact ⟨j, hx, hj⟩)
  obtain ⟨ξ, η, hξ, hηP, hrel⟩ := (holoSheafM X).leray_surj (Dsc e 1) (Dsc e (1 / 2))
    (isOpen_Dsc e 1) (isOpen_Dsc e _) id (fun j => Dsc_mono e h121 j) hcov' hH ζ hζ
  have h341 : (3 / 4 : ℝ) < 1 := by norm_num
  have hS : ∀ j k, Dsc e (3 / 4) j ∩ Dsc e (3 / 4) k ⊆ Dsc e 1 j ∩ Dsc e 1 k := fun j k =>
    inter_subset_inter (Dsc_mono e h341.le j) (Dsc_mono e h341.le k)
  have hg : ∀ p : ι × ι, DifferentiableOn ℂ (ξ p.1 p.2 ∘ (e p.1).symm) (Ac e (3 / 4) p.1 p.2) := fun p =>
    (mdiffOn_iff_chart (he p.1) (inter_subset_left.trans (Dsc_subset_source e _ p.1))).1
      ((hξ.1 p.1 p.2).mono (hS p.1 p.2))
  have hM : ∀ p : ι × ι, ∃ M, ∀ w ∈ Ac e (3 / 4) p.1 p.2, ‖(ξ p.1 p.2 ∘ (e p.1).symm) w‖ ≤ M :=
    fun p => exists_bound_Ac e h341 (hT p.1) (hT p.2) (hξ.1 p.1 p.2).continuousOn
  choose M hM using hM
  let ξc : C1 e (3 / 4) := WithLp.toLp 2 fun p =>
    bergOfBounded (isOpen_Ac e _ p.1 p.2) (volume_Ac_ne_top e _ p.1 p.2) (hg p) (hM p)
  have hcf : ∀ j k, ∀ x ∈ Dsc e (3 / 4) j ∩ Dsc e (3 / 4) k, cf e ξc j k x = ξ j k x := by
    intro j k x hx
    change bergRep (bergOfBounded (isOpen_Ac e _ j k) (volume_Ac_ne_top e _ j k) (hg (j, k)) (hM (j, k)))
      (e j x) = ξ j k x
    rw [bergRep_bergOfBounded (isOpen_Ac e _ j k) _ _ _ (mem_Ac e hx)]
    simp [(e j).left_inv hx.1.1]
  have hmem : ξc ∈ Z1 (e := e) (3 / 4) := fun j k l x hx => by
    rw [hcf j l x ⟨hx.1.1, hx.2⟩, hcf j k x hx.1, hcf k l x ⟨hx.1.2, hx.2⟩]
    exact hξ.2 j k l x ⟨⟨(hS j k hx.1).1, (hS j k hx.1).2⟩, Dsc_mono e h341.le l hx.2⟩
  refine ⟨ξc, hmem, η, hηP, fun j k x hx => ?_⟩
  have h34 : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
  rw [hcf j k x ⟨Dsc_mono e h34 j hx.1, Dsc_mono e h34 k hx.2⟩]
  exact hrel j k x hx

omit hcov in
/-- **Graph points**: a coboundary of a holomorphic 0-cochain on the half discs lies in `Gr`. -/
theorem exists_mem_Gr (η : ι → X → ℂ) (hη : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η k) (Dsc e (1 / 2) k))
    (c : C1 e (1 / 2))
    (hc : ∀ j k, ∀ x ∈ Dsc e (1 / 2) j ∩ Dsc e (1 / 2) k, cf e c j k x = η k x - η j x) :
    ∃ a : C0q ι, (WithLp.toLp 2 (a, c) : AmbQ e) ∈ Gr e := by
  have h14 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hTq : ∀ i, ball (0 : ℂ) (1 / 4) ⊆ (e i).target := fun i =>
    (ball_subset_ball (by norm_num)).trans (hT i)
  have hg : ∀ k, DifferentiableOn ℂ (η k ∘ (e k).symm) (ball (0 : ℂ) (1 / 4)) := fun k => by
    have := (mdiffOn_iff_chart (he k) (Dsc_subset_source e (1 / 4) k)).1 ((hη k).mono (Dsc_mono e h14.le k))
    rwa [image_Dsc e (hTq k)] at this
  have hM : ∀ k, ∃ M, ∀ w ∈ ball (0 : ℂ) (1 / 4), ‖(η k ∘ (e k).symm) w‖ ≤ M := fun k => by
    obtain ⟨K, hK, hsK, hKs⟩ := exists_compact_Dsc e h14 ((ball_subset_ball (by norm_num)).trans (hT k))
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((hη k).continuousOn.mono hKs)
    refine ⟨M, fun w hw => hM _ (hsK ?_)⟩
    refine ⟨(e k).map_target (hTq k hw), ?_⟩
    change e k ((e k).symm w) ∈ ball 0 (1 / 4)
    rw [(e k).right_inv (hTq k hw)]; exact hw
  choose M hM using hM
  refine ⟨WithLp.toLp 2 fun k => bergOfBounded isOpen_ball measure_ball_lt_top.ne (hg k) (hM k),
    η, hη, fun k x hx => ?_, hc⟩
  change bergRep (bergOfBounded isOpen_ball measure_ball_lt_top.ne (hg k) (hM k)) (e k x) = η k x
  rw [bergRep_bergOfBounded isOpen_ball _ _ _ (mem_preimage.1 hx.2)]
  simp [(e k).left_inv hx.1]

/-- **Surjectivity**: every `L²` cocycle on the half discs is a restricted `¾`-cocycle plus the
coboundary component of a graph point. -/
theorem surj_resC1_add_sndP (ζ : C1 e (1 / 2)) (hζ : ζ ∈ Z1 (e := e) (1 / 2)) :
    ∃ a ∈ Z1 (e := e) (3 / 4), ∃ b ∈ Gr e,
      resC1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) a + sndP e b = ζ := by
  have h34 : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
  obtain ⟨ξ, hξ, η, hη, hrel⟩ := exists_L2_rep he hT hcov (cf e ζ)
    ⟨fun j k => mdiffOn_cf he _ j k, fun j k l x hx => hζ j k l x hx⟩
  have hc : ∀ j k, ∀ x ∈ Dsc e (1 / 2) j ∩ Dsc e (1 / 2) k,
      cf e (ζ - resC1 h34 ξ) j k x = η k x - η j x := fun j k x hx => by
    rw [cf_sub _ _ hx, cf_resC1 h34 _ hx, hrel j k x hx]
    ring
  obtain ⟨a, ha⟩ := exists_mem_Gr he hT η hη _ hc
  refine ⟨ξ, hξ, _, ha, ?_⟩
  rw [sndP_apply]
  simp only [WithLp.ofLp_toLp]
  abel

/-- **Forster 14.9 on a disc atlas: holomorphic `H¹` of the half-disc cover is finite dimensional.** -/
theorem finite_H1_disc_cover :
    ∃ (n : ℕ) (b : Fin n → ι → ι → X → ℂ),
      (∀ m, (holoSheafM X).IsCocycle (Dsc e (1 / 2)) (b m)) ∧
      ∀ ζ, (holoSheafM X).IsCocycle (Dsc e (1 / 2)) ζ → ∃ t : Fin n → ℂ,
        (holoSheafM X).IsCobdry (Dsc e (1 / 2)) fun j k x => ζ j k x - ∑ m, t m * b m j k x := by
  have h34 : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hTs : ∀ i, ball (0 : ℂ) (3 / 4) ⊆ (e i).target := fun i =>
    (ball_subset_ball (by norm_num)).trans (hT i)
  obtain ⟨n, s, hsZ, hspan⟩ := exists_fin_span_of_compact_add_surj (resC1 h34.le) (sndP e)
    (Z1 (e := e) (3 / 4)) (Gr e) (Z1 (e := e) (1 / 2)) (isClosed_Z1 _) (isClosed_Gr he hcov)
    (isClosed_Z1 _) (isCompactOperator_resC1 h34 hTs) (fun a ha => resC1_mem h34.le ha)
    (fun b hb => sndP_mem_Z1 hb) (surj_resC1_add_sndP he hT hcov)
  refine ⟨n, fun m => cf e (s m), fun m => ⟨fun j k => mdiffOn_cf he _ j k,
    fun j k l x hx => hsZ m j k l x hx⟩, fun ζ hζ => ?_⟩
  obtain ⟨ξ, hξ, η, hη, hrel⟩ := exists_L2_rep he hT hcov ζ hζ
  obtain ⟨t, g, hg, hy⟩ := hspan (resC1 h34.le ξ) (resC1_mem h34.le hξ)
  obtain ⟨η', hη'd, -, hη'c⟩ := hg
  refine ⟨t, fun k => η k + η' k, fun k => (hη k).add (hη'd k), fun j k x hx => ?_⟩
  have h1 := congrArg (fun c => cf e c j k x) hy
  rw [cf_resC1 h34.le _ hx, cf_add _ _ hx, cf_sum _ _ hx, sndP_apply, hη'c j k x hx] at h1
  simp only [Pi.add_apply]
  rw [hrel j k x hx]
  linear_combination h1

end surj

/-- **Finiteness of `H¹(X, 𝒪)` for compact Riemann surfaces (Forster 14.9).** A compact Hausdorff
one-dimensional complex manifold has a finite open cover `V` by chart discs, each of which is a Leray
set (`H¹ = 0` for every finite open cover of it), whose holomorphic Čech `H¹` is finite dimensional. -/
theorem finite_H1_compact (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set X), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      (∀ i, ∀ (κ : Type) [Fintype κ] (U : κ → Set X), (∀ a, IsOpen (U a)) → ⋃ a, U a = V i →
        (holoSheafM X).H1Zero U) ∧
      ∃ (n : ℕ) (b : Fin n → ι → ι → X → ℂ), (∀ m, (holoSheafM X).IsCocycle V (b m)) ∧
        ∀ ζ, (holoSheafM X).IsCocycle V ζ → ∃ t : Fin n → ℂ,
          (holoSheafM X).IsCobdry V fun j k x => ζ j k x - ∑ m, t m * b m j k x := by
  obtain ⟨ι, hι, e, he, hT, hcov⟩ := exists_disc_atlas X
  have hcov' : ∀ x, ∃ i, x ∈ Dsc e (1 / 4) i := fun x => by
    have hx : x ∈ ⋃ i, (e i).symm '' ball (0 : ℂ) (1 / 4) := hcov ▸ mem_univ x
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    have hwt : w ∈ (e i).target := hT i (ball_subset_ball (by norm_num) hw)
    refine ⟨i, (e i).map_target hwt, ?_⟩
    change e i ((e i).symm w) ∈ ball 0 (1 / 4)
    rw [(e i).right_inv hwt]; exact hw
  refine ⟨ι, hι, Dsc e (1 / 2), isOpen_Dsc e _, ?_, fun i κ _ U hUo hUc => ?_,
    finite_H1_disc_cover he hT hcov'⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hcov' x
    exact mem_iUnion.2 ⟨i, Dsc_mono e (by norm_num) i hi⟩
  · exact h1Zero_chart_disc (he i) (Dsc_subset_source e _ i) (by norm_num)
      (image_Dsc e ((ball_subset_ball (by norm_num)).trans (hT i))) U hUo hUc

end Artin

end StableAdams.EtaleHomotopyType
