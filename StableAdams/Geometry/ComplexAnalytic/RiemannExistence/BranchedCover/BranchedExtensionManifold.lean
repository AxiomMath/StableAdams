module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.BranchedExtension
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicTransition
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The complex structure of the global branched extension

Let `Y` be a one-dimensional complex manifold (`ChartedSpace ℂ Y`, `IsManifold 𝓘(ℂ) ω Y`). Its disc charts
are holomorphic (`HoloDiscCharts`): each inverse `discChart C b : Y → ℂ` lies in the maximal holomorphic
atlas of `Y`.

The glued space `GX` of the global branched extension receives two kinds of charts:
* `chartA e` near a point `ι e` of the open part: `chartAt (f e) ∘ qG` through local inverses of the
  covering;
* `chartB b k` near the centre `(b, k)`: the disc coordinate `z` of the `k`-th sheet over `φ b`.

In these charts `qG` is `z ↦ φ b (z ^ m)` near a centre.
-/

noncomputable section

open Topology Set
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

instance : Nonempty Dd := ⟨cenD⟩

lemma isOpenEmbedding_ddVal : IsOpenEmbedding (Subtype.val : Dd → ℂ) :=
  (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal

/-- `D ⊆ ℂ` as an open partial homeomorphism. -/
def ddP : OpenPartialHomeomorph Dd ℂ := isOpenEmbedding_ddVal.toOpenPartialHomeomorph _

lemma ddP_target : ddP.target = {u : ℂ | ‖u‖ < 1} := by
  rw [ddP, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext u
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨u, h⟩, rfl⟩⟩

lemma ddP_symm_apply {u : ℂ} (hu : ‖u‖ < 1) : ddP.symm u = ⟨u, hu⟩ :=
  isOpenEmbedding_ddVal.toOpenPartialHomeomorph_left_inv (x := (⟨u, hu⟩ : Dd))

section complex

variable {Y : Type} [TopologicalSpace Y] {B : Set Y} (C : DiscCharts B)

/-- The disc chart `φ b (D) → ℂ`, inverse to `φ b`. -/
def discChart (b : B) : OpenPartialHomeomorph Y ℂ :=
  ((C.emb b).toOpenPartialHomeomorph (C.φ b)).symm.trans ddP

lemma discChart_symm_apply (b : B) {u : ℂ} (hu : ‖u‖ < 1) :
    (discChart C b).symm u = C.φ b ⟨u, hu⟩ := by
  change (C.emb b).toOpenPartialHomeomorph (C.φ b) (ddP.symm u) = _
  rw [ddP_symm_apply hu]
  rfl

lemma discChart_target (b : B) : (discChart C b).target = {u : ℂ | ‖u‖ < 1} := by
  rw [discChart, OpenPartialHomeomorph.trans_target, ddP_target]
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ, and_true]

variable [ChartedSpace ℂ Y]

/-- **Holomorphic disc charts**: each disc chart belongs to the maximal holomorphic atlas of `Y`. -/
def HoloDiscCharts : Prop := ∀ b, discChart C b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y

end complex

section charts

variable {Y : Type} [TopologicalSpace Y] {B : Set Y} (C : DiscCharts B) [ChartedSpace ℂ Y]
  {E : Type} [TopologicalSpace E] {f : E → (Bᶜ : Set Y)} (hf : IsCoveringMap f)
  (hfin : ∀ y, (f ⁻¹' {y}).Finite) [hB : Fact (IsClosed B)]

/-- `Y ∖ B ⊆ Y` as an open partial homeomorphism. -/
def bcP (y : (Bᶜ : Set Y)) : OpenPartialHomeomorph (Bᶜ : Set Y) Y :=
  have : Nonempty (Bᶜ : Set Y) := ⟨y⟩
  hB.out.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _

/-- A local inverse of the covering at `e`. -/
def σl (e : E) : OpenPartialHomeomorph E (Bᶜ : Set Y) := (hf.isLocalHomeomorph e).choose

lemma mem_σl (e : E) : e ∈ (σl hf e).source := (hf.isLocalHomeomorph e).choose_spec.1

lemma σl_eq (e : E) : f = σl hf e := (hf.isLocalHomeomorph e).choose_spec.2

/-- `ι` as an open partial homeomorphism. -/
def ιP (e : E) : OpenPartialHomeomorph E (GX C hf hfin) :=
  have : Nonempty E := ⟨e⟩
  (isOpenEmbedding_ιG C hf hfin).toOpenPartialHomeomorph _

/-- **The chart at a point of the open part**: `chartAt (f e) ∘ qG`. -/
def chartA (e : E) : OpenPartialHomeomorph (GX C hf hfin) ℂ :=
  (ιP C hf hfin e).symm ≫ₕ (σl hf e ≫ₕ (bcP (f e) ≫ₕ chartAt ℂ (f e).1))

lemma ιP_apply (e e' : E) : ιP C hf hfin e e' = ιG C hf hfin e' := rfl

lemma ιP_symm_apply (e e' : E) : (ιP C hf hfin e).symm (ιG C hf hfin e') = e' := by
  have : Nonempty E := ⟨e⟩
  exact (isOpenEmbedding_ιG C hf hfin).toOpenPartialHomeomorph_left_inv

lemma ιP_target (e : E) : (ιP C hf hfin e).target = range (ιG C hf hfin) := by
  have : Nonempty E := ⟨e⟩
  exact IsOpenEmbedding.toOpenPartialHomeomorph_target (ιG C hf hfin) (isOpenEmbedding_ιG C hf hfin)

lemma chartA_source_sub (e : E) {x : GX C hf hfin} (hx : x ∈ (chartA C hf hfin e).source) :
    ∃ e', x = ιG C hf hfin e' ∧ e' ∈ (σl hf e).source ∧ (f e').1 ∈ (chartAt ℂ (f e).1).source := by
  rw [chartA, OpenPartialHomeomorph.trans_source] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [OpenPartialHomeomorph.symm_source, ιP_target] at hx1
  obtain ⟨e', rfl⟩ := hx1
  rw [mem_preimage, ιP_symm_apply, OpenPartialHomeomorph.trans_source] at hx2
  obtain ⟨h1, h2⟩ := hx2
  rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h2
  refine ⟨e', rfl, h1, ?_⟩
  have := h2.2
  rw [mem_preimage, ← σl_eq hf e] at this
  exact this

lemma chartA_apply (e e' : E) :
    chartA C hf hfin e (ιG C hf hfin e') = chartAt ℂ (f e).1 (f e').1 := by
  change chartAt ℂ (f e).1 ((σl hf e ((ιP C hf hfin e).symm (ιG C hf hfin e'))).1) = _
  rw [ιP_symm_apply, ← σl_eq hf e]

lemma chartA_apply_qG (e : E) {x : GX C hf hfin} (hx : x ∈ (chartA C hf hfin e).source) :
    chartA C hf hfin e x = chartAt ℂ (f e).1 (qG C hf hfin x) := by
  obtain ⟨e', rfl, -, -⟩ := chartA_source_sub C hf hfin e hx
  rw [chartA_apply]
  rfl

lemma qG_mem_of_chartA (e : E) {x : GX C hf hfin} (hx : x ∈ (chartA C hf hfin e).source) :
    qG C hf hfin x ∈ (chartAt ℂ (f e).1).source := by
  obtain ⟨e', rfl, -, h⟩ := chartA_source_sub C hf hfin e hx
  exact h

lemma mem_range_of_chartA (e : E) {x : GX C hf hfin} (hx : x ∈ (chartA C hf hfin e).source) :
    x ∈ range (ιG C hf hfin) := by
  obtain ⟨e', rfl, -, -⟩ := chartA_source_sub C hf hfin e hx
  exact ⟨e', rfl⟩

lemma mem_chartA_source (e : E) : ιG C hf hfin e ∈ (chartA C hf hfin e).source := by
  rw [chartA, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ιP_target]
  refine ⟨⟨e, rfl⟩, ?_⟩
  rw [mem_preimage, ιP_symm_apply, OpenPartialHomeomorph.trans_source]
  refine ⟨mem_σl hf e, ?_⟩
  rw [mem_preimage, OpenPartialHomeomorph.trans_source]
  refine ⟨mem_univ _, ?_⟩
  rw [mem_preimage, ← σl_eq hf e]
  exact mem_chart_source ℂ _

lemma qG_chartA_symm (e : E) {w : ℂ} (hw : w ∈ (chartA C hf hfin e).target) :
    qG C hf hfin ((chartA C hf hfin e).symm w) = (chartAt ℂ (f e).1).symm w ∧
      w ∈ (chartAt ℂ (f e).1).target := by
  have hs := (chartA C hf hfin e).map_target hw
  have hr := (chartA C hf hfin e).right_inv hw
  rw [chartA_apply_qG C hf hfin e hs] at hr
  have hq := qG_mem_of_chartA C hf hfin e hs
  constructor
  · conv_rhs => rw [← hr]
    rw [(chartAt ℂ (f e).1).left_inv hq]
  · rw [← hr]
    exact (chartAt ℂ (f e).1).map_source hq

/-- The `k`-th sheet over `φ b` as an open embedding `D → GX`. -/
def embB (b : B) (k : Kb C hf hfin b) : Dd → GX C hf hfin := fun z => ψ C hf hfin b ⟨k, z⟩

lemma isOpenEmbedding_embB (b : B) (k : Kb C hf hfin b) : IsOpenEmbedding (embB C hf hfin b k) :=
  (isOpenEmbedding_ψ C hf hfin b).comp IsOpenEmbedding.sigmaMk

/-- **The chart at a centre**: the disc coordinate of its sheet. -/
def chartB (b : B) (k : Kb C hf hfin b) : OpenPartialHomeomorph (GX C hf hfin) ℂ :=
  ((isOpenEmbedding_embB C hf hfin b k).toOpenPartialHomeomorph _).symm ≫ₕ ddP

lemma chartB_source (b : B) (k : Kb C hf hfin b) :
    (chartB C hf hfin b k).source = range (embB C hf hfin b k) := by
  rw [chartB, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext x
  simp only [mem_inter_iff, mem_preimage, ddP, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    mem_univ, and_true]

lemma chartB_apply (b : B) (k : Kb C hf hfin b) (z : Dd) :
    chartB C hf hfin b k (embB C hf hfin b k z) = z.1 := by
  change ddP (((isOpenEmbedding_embB C hf hfin b k).toOpenPartialHomeomorph _).symm
    (embB C hf hfin b k z)) = z.1
  rw [(isOpenEmbedding_embB C hf hfin b k).toOpenPartialHomeomorph_left_inv]
  rfl

lemma chartB_target (b : B) (k : Kb C hf hfin b) :
    (chartB C hf hfin b k).target = {u : ℂ | ‖u‖ < 1} := by
  rw [chartB, OpenPartialHomeomorph.trans_target, ddP_target]
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ, and_true]

lemma chartB_symm_apply (b : B) (k : Kb C hf hfin b) {u : ℂ} (hu : ‖u‖ < 1) :
    (chartB C hf hfin b k).symm u = ψ C hf hfin b ⟨k, ⟨u, hu⟩⟩ := by
  change (isOpenEmbedding_embB C hf hfin b k).toOpenPartialHomeomorph _ (ddP.symm u) = _
  rw [ddP_symm_apply hu]
  rfl

lemma mem_chartB_source (b : B) (k : Kb C hf hfin b) :
    cenG C hf hfin b k ∈ (chartB C hf hfin b k).source := by
  rw [chartB_source]
  exact ⟨cenD, ψ_of_eq C hf hfin b ⟨k, cenD⟩ rfl⟩

/-- The chart assignment on `GX`. -/
def chartGX : GX C hf hfin → OpenPartialHomeomorph (GX C hf hfin) ℂ
  | Sum.inl e => chartA C hf hfin e
  | Sum.inr p => chartB C hf hfin p.1 p.2

/-- **The charted-space structure of the branched extension.** -/
instance chartedSpaceGX : ChartedSpace ℂ (GX C hf hfin) where
  atlas := range (chartGX C hf hfin)
  chartAt := chartGX C hf hfin
  mem_chart_source x := by
    rcases x with e | ⟨b, k⟩
    · exact mem_chartA_source C hf hfin e
    · exact mem_chartB_source C hf hfin b k
  chart_mem_atlas x := ⟨x, rfl⟩

end charts

section manifold

variable {Y : Type} [TopologicalSpace Y] {B : Set Y} (C : DiscCharts B) [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] (hH : HoloDiscCharts C)
  {E : Type} [TopologicalSpace E] {f : E → (Bᶜ : Set Y)} (hf : IsCoveringMap f)
  (hfin : ∀ y, (f ⁻¹' {y}).Finite) [hB : Fact (IsClosed B)]

lemma norm_pow_lt_one {u : ℂ} (hu : ‖u‖ < 1) (m : ℕ) (hm : 0 < m) : ‖u ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu hm.ne'

omit [IsManifold 𝓘(ℂ) ω Y] in
lemma qG_chartB_symm (b : B) (k : Kb C hf hfin b) {u : ℂ} (hu : ‖u‖ < 1) :
    qG C hf hfin ((chartB C hf hfin b k).symm u) =
      (discChart C b).symm (u ^ mb C hf hfin b k) := by
  rw [chartB_symm_apply C hf hfin b k hu, qG_ψ,
    discChart_symm_apply C b (norm_pow_lt_one hu _ (mb_pos C hf hfin b k))]
  congr 1

/-- The holomorphic local transition `u ↦ chartAt y (φ b u)`. -/
def Gt (b : B) (y : Y) : OpenPartialHomeomorph ℂ ℂ := (discChart C b).symm ≫ₕ chartAt ℂ y

include hH in
lemma Gt_mem (b : B) (y : Y) : Gt C b y ∈ contDiffGroupoid ω 𝓘(ℂ) :=
  IsManifold.compatible_of_mem_maximalAtlas (hH b) (IsManifold.chart_mem_maximalAtlas y)

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- On the source of `chartB⁻¹ ≫ chartA`, the transition is `Gt (u ^ m)`. -/
lemma transBA_eq (b : B) (k : Kb C hf hfin b) (e : E) {u : ℂ}
    (hu : u ∈ ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e).source) :
    ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e) u = Gt C b (f e).1 (u ^ mb C hf hfin b k) ∧
      u ^ mb C hf hfin b k ∈ (Gt C b (f e).1).source ∧ u ≠ 0 := by
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨hu1, hu2⟩ := hu
  rw [OpenPartialHomeomorph.symm_source, chartB_target] at hu1
  rw [mem_preimage] at hu2
  have hq := qG_mem_of_chartA C hf hfin e hu2
  rw [qG_chartB_symm C hf hfin b k hu1] at hq
  refine ⟨?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chartA_apply_qG C hf hfin e hu2,
      qG_chartB_symm C hf hfin b k hu1]
    rfl
  · rw [Gt, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, discChart_target]
    exact ⟨norm_pow_lt_one hu1 _ (mb_pos C hf hfin b k), hq⟩
  · rintro rfl
    have hr := mem_range_of_chartA C hf hfin e hu2
    rw [chartB_symm_apply C hf hfin b k hu1, ψ_of_eq C hf hfin b _ rfl] at hr
    obtain ⟨e', he'⟩ := hr
    exact Sum.inl_ne_inr he'

include hH in
lemma transBA_hasDerivAt (b : B) (k : Kb C hf hfin b) (e : E) {u : ℂ}
    (hu : u ∈ ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e).source) :
    HasDerivAt ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e)
      (deriv (Gt C b (f e).1) (u ^ mb C hf hfin b k) *
        ((mb C hf hfin b k : ℂ) * u ^ (mb C hf hfin b k - 1))) u ∧
      deriv (Gt C b (f e).1) (u ^ mb C hf hfin b k) *
        ((mb C hf hfin b k : ℂ) * u ^ (mb C hf hfin b k - 1)) ≠ 0 := by
  obtain ⟨-, hsrc, hu0⟩ := transBA_eq C hf hfin b k e hu
  have hGd : DifferentiableAt ℂ (Gt C b (f e).1) (u ^ mb C hf hfin b k) :=
    (differentiableOn_of_mem_groupoid (Gt_mem C hH b (f e).1) _ hsrc).differentiableAt
      ((Gt C b (f e).1).open_source.mem_nhds hsrc)
  have hcomp : HasDerivAt (fun v => Gt C b (f e).1 (v ^ mb C hf hfin b k))
      (deriv (Gt C b (f e).1) (u ^ mb C hf hfin b k) *
        ((mb C hf hfin b k : ℂ) * u ^ (mb C hf hfin b k - 1))) u :=
    hGd.hasDerivAt.comp u (hasDerivAt_pow _ u)
  have heq : ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e) =ᶠ[𝓝 u]
      fun v => Gt C b (f e).1 (v ^ mb C hf hfin b k) :=
    Filter.eventually_of_mem (OpenPartialHomeomorph.open_source _ |>.mem_nhds hu) fun v hv =>
      (transBA_eq C hf hfin b k e hv).1
  refine ⟨hcomp.congr_of_eventuallyEq heq, ?_⟩
  refine mul_ne_zero (deriv_ne_zero_of_mem_groupoid (Gt_mem C hH b (f e).1) hsrc) ?_
  exact mul_ne_zero (by exact_mod_cast (mb_pos C hf hfin b k).ne') (pow_ne_zero _ hu0)

include hH in
lemma transBA_diff (b : B) (k : Kb C hf hfin b) (e : E) :
    DifferentiableOn ℂ ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e)
      ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e).source := fun u hu =>
  (transBA_hasDerivAt C hH hf hfin b k e hu).1.differentiableAt.differentiableWithinAt

include hH in
lemma transAB_diff (b : B) (k : Kb C hf hfin b) (e : E) :
    DifferentiableOn ℂ ((chartA C hf hfin e).symm ≫ₕ chartB C hf hfin b k)
      ((chartA C hf hfin e).symm ≫ₕ chartB C hf hfin b k).source := by
  have h := differentiableOn_symm_of_deriv_ne_zero
    ((chartB C hf hfin b k).symm ≫ₕ chartA C hf hfin e) (transBA_diff C hH hf hfin b k e)
    fun u hu => by
      rw [(transBA_hasDerivAt C hH hf hfin b k e hu).1.deriv]
      exact (transBA_hasDerivAt C hH hf hfin b k e hu).2
  exact h

lemma transAA_diff (e₁ e₂ : E) :
    DifferentiableOn ℂ ((chartA C hf hfin e₁).symm ≫ₕ chartA C hf hfin e₂)
      ((chartA C hf hfin e₁).symm ≫ₕ chartA C hf hfin e₂).source := by
  have hY : (chartAt ℂ (f e₁).1).symm.trans (chartAt ℂ (f e₂).1) ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    IsManifold.compatible_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _)
  refine (differentiableOn_of_mem_groupoid hY).mono ?_ |>.congr ?_
  · intro w hw
    rw [OpenPartialHomeomorph.trans_source] at hw ⊢
    obtain ⟨hw1, hw2⟩ := hw
    rw [OpenPartialHomeomorph.symm_source] at hw1 ⊢
    obtain ⟨hq, ht⟩ := qG_chartA_symm C hf hfin e₁ hw1
    refine ⟨ht, ?_⟩
    rw [mem_preimage, ← hq]
    exact qG_mem_of_chartA C hf hfin e₂ hw2
  · intro w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rw [OpenPartialHomeomorph.symm_source] at hw1
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chartA_apply_qG C hf hfin e₂ hw2,
      (qG_chartA_symm C hf hfin e₁ hw1).1]
    rfl

omit [IsManifold 𝓘(ℂ) ω Y] in
lemma transBB_diff (b b' : B) (k : Kb C hf hfin b) (k' : Kb C hf hfin b') :
    DifferentiableOn ℂ ((chartB C hf hfin b k).symm ≫ₕ chartB C hf hfin b' k')
      ((chartB C hf hfin b k).symm ≫ₕ chartB C hf hfin b' k').source := by
  refine differentiableOn_id.congr fun u hu => ?_
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨hu1, hu2⟩ := hu
  rw [OpenPartialHomeomorph.symm_source, chartB_target] at hu1
  rw [mem_preimage, chartB_source, chartB_symm_apply C hf hfin b k hu1] at hu2
  obtain ⟨z', hz'⟩ := hu2
  have hbb : b' = b := by
    by_contra hne
    have h1 := qG_ψ_mem C hf hfin b ⟨k, ⟨u, hu1⟩⟩
    have h2 := qG_ψ_mem C hf hfin b' ⟨k', z'⟩
    change qG C hf hfin (embB C hf hfin b' k' z') ∈ _ at h2
    rw [hz'] at h2
    exact (C.disj b' b hne).ne_of_mem h2 h1 rfl
  subst hbb
  have hinj := ψ_injective C hf hfin b' hz'
  have hk : k' = k := (Sigma.mk.inj_iff.1 hinj).1
  subst hk
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chartB_symm_apply C hf hfin b' k' hu1]
  change chartB C hf hfin b' k' (embB C hf hfin b' k' ⟨u, hu1⟩) = u
  rw [chartB_apply]

include hH in
lemma trans_diff (x x' : GX C hf hfin) :
    DifferentiableOn ℂ ((chartGX C hf hfin x).symm ≫ₕ chartGX C hf hfin x')
      ((chartGX C hf hfin x).symm ≫ₕ chartGX C hf hfin x').source := by
  rcases x with e | ⟨b, k⟩ <;> rcases x' with e' | ⟨b', k'⟩
  · exact transAA_diff C hf hfin e e'
  · exact transAB_diff C hH hf hfin b' k' e
  · exact transBA_diff C hH hf hfin b k e'
  · exact transBB_diff C hf hfin b b' k k'

include hH in
/-- **The branched extension is a one-dimensional complex manifold.** -/
theorem isManifold_GX : IsManifold 𝓘(ℂ) ω (GX C hf hfin) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  exact (trans_diff C hH hf hfin x x').contDiffOn (OpenPartialHomeomorph.open_source _)

include hH in
/-- **The projection of the branched extension is holomorphic.** -/
theorem mdifferentiable_qG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (qG C hf hfin) := by
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_qG C hf hfin).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id]
  rw [differentiableWithinAt_univ]
  rcases x with e | ⟨b, k⟩
  · -- in the chart `chartA e` the map is a transition map of `Y`
    let ch := chartAt ℂ (f e).1
    have hY : ch.symm.trans ch ∈ contDiffGroupoid ω 𝓘(ℂ) :=
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas _)
    have hx := mem_chartA_source C hf hfin e
    let w₀ := chartA C hf hfin e (ιG C hf hfin e)
    have hw₀ : w₀ ∈ (chartA C hf hfin e).target := (chartA C hf hfin e).map_source hx
    have hsrc : w₀ ∈ (ch.symm.trans ch).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      obtain ⟨hq, ht⟩ := qG_chartA_symm C hf hfin e hw₀
      refine ⟨ht, ?_⟩
      rw [mem_preimage, ← hq]
      exact qG_mem_of_chartA C hf hfin e ((chartA C hf hfin e).map_target hw₀)
    have hd := (differentiableOn_of_mem_groupoid hY _ hsrc).differentiableAt
      ((ch.symm.trans ch).open_source.mem_nhds hsrc)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(chartA C hf hfin e).open_target.mem_nhds hw₀] with w hw
    change chartAt ℂ (qG C hf hfin (ιG C hf hfin e)) (qG C hf hfin ((chartA C hf hfin e).symm w)) =
      ch (ch.symm w)
    rw [(qG_chartA_symm C hf hfin e hw).1]
    rfl
  · -- in the chart `chartB b k` the map is `u ↦ Gt (u ^ m)`
    have h0 : (0 : ℂ) ^ mb C hf hfin b k ∈ (Gt C b b).source := by
      rw [zero_pow (mb_pos C hf hfin b k).ne', Gt, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, discChart_target]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, discChart_symm_apply C b (by simp)]
      have : (⟨0, by simp⟩ : Dd) = cenD := rfl
      rw [this, C.cen]
      exact mem_chart_source ℂ _
    have hGd : DifferentiableAt ℂ (Gt C b b) ((0 : ℂ) ^ mb C hf hfin b k) :=
      (differentiableOn_of_mem_groupoid (Gt_mem C hH b b) _ h0).differentiableAt
        ((Gt C b b).open_source.mem_nhds h0)
    have hc : chartB C hf hfin b k (cenG C hf hfin b k) = 0 := by
      have : cenG C hf hfin b k = embB C hf hfin b k cenD := (ψ_of_eq C hf hfin b ⟨k, cenD⟩ rfl).symm
      rw [this, chartB_apply]
      rfl
    change DifferentiableAt ℂ (fun u => chartAt ℂ (qG C hf hfin (cenG C hf hfin b k))
      (qG C hf hfin ((chartB C hf hfin b k).symm u))) (chartB C hf hfin b k (cenG C hf hfin b k))
    rw [hc]
    refine (hGd.comp (0 : ℂ) (differentiableAt_pow _)).congr_of_eventuallyEq ?_
    have hball : {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hball] with u hu
    rw [qG_chartB_symm C hf hfin b k hu]
    rfl

end manifold

end Artin

end StableAdams.EtaleHomotopyType
