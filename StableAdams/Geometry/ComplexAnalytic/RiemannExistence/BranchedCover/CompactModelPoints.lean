module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelExtension
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.FiberSeparationBranchPoint
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of the compact model over `ℂ` are points of the integral closure

Let `X` be a Hausdorff one-dimensional complex manifold with a holomorphic map `q : X → RS` with
finite fibres, and let `ι : E → X` be an open embedding with `q ∘ ι = p`, compatible with the
charts, whose dense image is `q⁻¹ (BS S)ᶜ`. Write `Ω = q⁻¹(ℂ) ⊆ X`.

* `eqOn_of_comp_eq`: continuous functions on `Ω` agreeing on `range ι` agree on `Ω`;
* **`ΨC x : AffPt (Cint S p)`** for `x ∈ Ω`, `c ↦ extF c x`, an algebra map, continuous in `x`
  (`continuous_ΨC`), with `ΨC (ι e) c = c e` and `ΨC x (coordinate) = chart0 (q x)`;
* `mem_modAlg_comp`: a function holomorphic on `Ω` with polynomial growth in `chart0 ∘ q`
  restricts along `ι` to an element of `modAlg S p`; `bddNearS_comp`: for `q` proper, a function
  continuous on `Ω` restricts along `ι` to a function satisfying `BddNearS S p`;
* **`injective_ΨC`**: `ΨC` is injective (coordinate, then `exists_sep_fibre_any`).
-/

noncomputable section

open Set Topology Filter Metric OnePoint Polynomial StableAdams.AlgebraicPermutativeCategories
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → RS} {ι : E → X}

/-- `Ω = q⁻¹(ℂ)`. -/
abbrev Ωq (q : X → RS) : Set X := q ⁻¹' range ((↑) : ℂ → RS)

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
lemma range_subset_Ωq (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS)) : range ι ⊆ Ωq q := by
  rintro _ ⟨e, rfl⟩
  exact ⟨_, (hqι e).symm⟩

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
/-- Continuous functions on `Ω` agreeing on `range ι` agree on `Ω`. -/
lemma eqOn_of_comp_eq (hdense : Dense (range ι)) (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS))
    {F₁ F₂ : X → ℂ} (h₁ : ContinuousOn F₁ (Ωq q)) (h₂ : ContinuousOn F₂ (Ωq q))
    (h : ∀ e, F₁ (ι e) = F₂ (ι e)) : EqOn F₁ F₂ (Ωq q) := by
  refine EqOn.of_subset_closure (s := range ι) ?_ h₁ h₂ (range_subset_Ωq hqι) ?_
  · rintro _ ⟨e, rfl⟩; exact h e
  · intro x _; rw [hdense.closure_eq]; trivial

variable (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (hι : IsOpenEmbedding ι)
  (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS))
  (hch : ∀ e y, y ∈ (chartAt ℂ (ι e)).source → q y ∈ range ((↑) : ℂ → RS) ∧
    chartAt ℂ (ι e) y = chart0 (q y))
  (hfib : ∀ y, (q ⁻¹' {y}).Finite) (hrange : range ι = q ⁻¹' (BS S)ᶜ) (hdense : Dense (range ι))

include hq hι hqι hch hfib hrange in
lemma continuousOn_extF (c : Cint S p) : ContinuousOn (extF ι ((c : modAlg S p) : E → ℂ)) (Ωq q) :=
  (mdiffOn_extF hq hι hqι hch hfib hrange (c : modAlg S p).2.1 (bddNearS_of_mem_Cint c.2)).continuousOn

/-- **The point of `Cint` at `x ∈ Ω`.** -/
def ΨC (x : Ωq q) : AffPt (Cint S p) where
  toFun c := extF ι ((c : modAlg S p) : E → ℂ) x
  map_one' := by
    refine (eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange 1)
      continuousOn_const fun e => ?_) x.2
    rw [extF_apply hι]; rfl
  map_mul' c c' := by
    refine (eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange (c * c'))
      ((continuousOn_extF hq hι hqι hch hfib hrange c).mul
        (continuousOn_extF hq hι hqι hch hfib hrange c')) fun e => ?_) x.2
    simp only [Pi.mul_apply]
    rw [extF_apply hι, extF_apply hι, extF_apply hι]; rfl
  map_zero' := by
    refine (eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange 0)
      continuousOn_const fun e => ?_) x.2
    rw [extF_apply hι]; rfl
  map_add' c c' := by
    refine (eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange (c + c'))
      ((continuousOn_extF hq hι hqι hch hfib hrange c).add
        (continuousOn_extF hq hι hqι hch hfib hrange c')) fun e => ?_) x.2
    simp only [Pi.add_apply]
    rw [extF_apply hι, extF_apply hι, extF_apply hι]; rfl
  commutes' r := by
    refine (eqOn_of_comp_eq hdense hqι
      (continuousOn_extF hq hι hqι hch hfib hrange (algebraMap ℂ (Cint S p) r))
      continuousOn_const fun e => ?_) x.2
    rw [extF_apply hι]; rfl

lemma ΨC_apply (x : Ωq q) (c : Cint S p) :
    ΨC hq hι hqι hch hfib hrange hdense x c = extF ι ((c : modAlg S p) : E → ℂ) x := rfl

lemma ΨC_ι (e : E) (c : Cint S p) :
    ΨC hq hι hqι hch hfib hrange hdense ⟨ι e, range_subset_Ωq hqι ⟨e, rfl⟩⟩ c =
      ((c : modAlg S p) : E → ℂ) e := extF_apply hι _ e

/-- The coordinate `t` as an element of `Cint`. -/
def coordC (S : Finset ℂ) (p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)) : Cint S p :=
  ⟨polyB S p Polynomial.X, polyB_mem_Cint _⟩

lemma coordC_apply (e : E) : (((coordC S p : Cint S p) : modAlg S p) : E → ℂ) e = (p e : ℂ) := by
  change ((polyB S p Polynomial.X : modAlg S p) : E → ℂ) e = _
  rw [polyB_apply, eval_X]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
include hq in
lemma continuousOn_chart0_q : ContinuousOn (fun y => chart0 (q y)) (Ωq q) := by
  intro y hy
  have h1 : q y ∈ chart0.source := by rw [chart0_source]; exact hy
  exact ((chart0.continuousAt h1).comp hq.continuous.continuousAt).continuousWithinAt

lemma ΨC_coordC (x : Ωq q) :
    ΨC hq hι hqι hch hfib hrange hdense x (coordC S p) = chart0 (q x) := by
  refine (eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange (coordC S p))
    (continuousOn_chart0_q hq) fun e => ?_) x.2
  rw [extF_apply hι, coordC_apply, hqι, chart0_coe]

theorem continuous_ΨC : Continuous (ΨC hq hι hqι hch hfib hrange hdense) := by
  rw [AffPt.continuous_iff]
  intro c
  exact (continuousOn_iff_continuous_domRestrict.1 (continuousOn_extF hq hι hqι hch hfib hrange c))

omit [T2Space X] in
include hq hι hqι hch in
/-- A function holomorphic on `Ω` with polynomial growth in `chart0 ∘ q` restricts to a moderate
holomorphic function on `E`. -/
theorem mem_modAlg_comp {G : X → ℂ} (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (Ωq q)) {K : ℝ} {L : ℕ}
    (hK : ∀ x ∈ Ωq q, ‖G x‖ ≤ K * (1 + ‖chart0 (q x)‖) ^ L) : (G ∘ ι) ∈ modAlg S p := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  refine ⟨?_, ⟨|K|, L, fun e => ?_⟩⟩
  · intro V sec hVo hsc hps t₁ ht₁
    set x := ι (sec t₁)
    set ce := chartAt ℂ x
    have hxs : x ∈ ce.source := mem_chart_source ℂ x
    have hΩo : IsOpen (Ωq q) := isOpen_range_coe.preimage hq.continuous
    set W := ce.source ∩ Ωq q
    have hWo : IsOpen W := ce.open_source.inter hΩo
    have hxW : x ∈ W := ⟨hxs, (hch _ x hxs).1⟩
    have hGW : DifferentiableOn ℂ (G ∘ ce.symm) (ce '' W) :=
      (mdiffOn_iff_chart (IsManifold.chart_mem_maximalAtlas x) inter_subset_left).1
        (hG.mono inter_subset_right)
    have hceW : IsOpen (ce '' W) := ce.isOpen_image_of_subset_source hWo inter_subset_left
    have hcet : ce x = t₁ := by
      rw [(hch _ x hxs).2, hqι]
      change chart0 (((p (sec t₁) : ℂ)) : RS) = t₁
      rw [chart0_coe]; exact hps t₁ ht₁
    have hGt : DifferentiableAt ℂ (G ∘ ce.symm) t₁ :=
      (hGW t₁ ⟨x, hxW, hcet⟩).differentiableAt (hceW.mem_nhds ⟨x, hxW, hcet⟩)
    have hcont : ContinuousAt (fun t => ι (sec t)) t₁ :=
      hι.continuous.continuousAt.comp (hsc.continuousAt (hVo.mem_nhds ht₁))
    have hev : (fun t => G (ι (sec t))) =ᶠ[𝓝 t₁] G ∘ ce.symm := by
      filter_upwards [hcont.preimage_mem_nhds (ce.open_source.mem_nhds hxs), hVo.mem_nhds ht₁]
        with t ht htV
      have h1 : ce (ι (sec t)) = t := by
        rw [(hch _ _ ht).2, hqι]
        change chart0 (((p (sec t) : ℂ)) : RS) = t
        rw [chart0_coe]; exact hps t htV
      have h2 : ce.symm (ce (ι (sec t))) = ι (sec t) := ce.left_inv ht
      rw [h1] at h2
      simp only [Function.comp_apply, h2]
    exact (hGt.congr_of_eventuallyEq hev).differentiableWithinAt
  · have h1 := hK (ι e) (range_subset_Ωq hqι ⟨e, rfl⟩)
    rw [hqι, chart0_coe] at h1
    have h2 : (1 + ‖(p e : ℂ)‖) ^ L ≤ vwt S L (p e) := by
      unfold vwt
      refine le_mul_of_one_le_right (by positivity) ?_
      exact Finset.one_le_prod₀ fun s _ => one_le_pow₀ (le_max_left _ _)
    calc ‖(G ∘ ι) e‖ ≤ K * (1 + ‖(p e : ℂ)‖) ^ L := h1
      _ ≤ |K| * (1 + ‖(p e : ℂ)‖) ^ L := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |K| * vwt S L (p e) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
include hqι in
/-- A function continuous on `Ω` is bounded near the punctures along `ι`. -/
theorem bddNearS_comp (hprop : IsProperMap q) {G : X → ℂ} (hG : ContinuousOn G (Ωq q)) :
    BddNearS S p (G ∘ ι) := by
  intro s _
  set Kc := q ⁻¹' (((↑) : ℂ → RS) '' closedBall s 1)
  have hKc : IsCompact Kc :=
    hprop.isCompact_preimage ((isCompact_closedBall s 1).image continuous_coe)
  have hKΩ : Kc ⊆ Ωq q := by
    rintro y ⟨z, -, hz⟩; exact ⟨z, hz⟩
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hG.mono hKΩ)
  refine ⟨1, one_pos, B, fun e he => hB (ι e) ?_⟩
  refine ⟨(p e : ℂ), ?_, (hqι e).symm⟩
  rw [mem_closedBall, dist_eq_norm]; exact he.le

variable [CompactSpace X] (hprop : IsProperMap q) (hp : IsCoveringMap p)
  (hpfin : ∀ y, (p ⁻¹' {y}).Finite)

include hprop hp hpfin in
/-- **The points of `Ω` are separated by `Cint`.** -/
theorem injective_ΨC : Function.Injective (ΨC hq hι hqι hch hfib hrange hdense) := by
  intro x₁ x₂ h12
  by_contra hne
  by_cases hT : chart0 (q x₁) = chart0 (q x₂)
  · have hq12 : q x₁ = q x₂ := eq_of_chart0_eq x₁.2 x₂.2 hT
    obtain ⟨G, hGd, hG1, hG2, K, L, hK⟩ :=
      exists_sep_fibre_any hq hfib (fun h => hne (Subtype.ext h)) hq12 x₁.2
    let c₀ : modAlg S p := ⟨G ∘ ι, mem_modAlg_comp hq hι hqι hch hGd hK⟩
    have hc₀ : c₀ ∈ Cint S p :=
      isIntegralElem_of_bdd hp hpfin c₀ (bddNearS_comp hqι hprop hGd.continuousOn)
    let c : Cint S p := ⟨c₀, hc₀⟩
    have hext : EqOn (extF ι ((c : modAlg S p) : E → ℂ)) G (Ωq q) :=
      eqOn_of_comp_eq hdense hqι (continuousOn_extF hq hι hqι hch hfib hrange c) hGd.continuousOn
        fun e => by rw [extF_apply hι]; rfl
    have := congrArg (fun χ : AffPt (Cint S p) => χ c) h12
    simp only [ΨC_apply] at this
    rw [hext x₁.2, hext x₂.2, hG2] at this
    exact hG1 this
  · have := congrArg (fun χ : AffPt (Cint S p) => χ (coordC S p)) h12
    simp only [ΨC_coordC] at this
    exact hT this

end Artin

end StableAdams.EtaleHomotopyType
