module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.BoundedNearPunctures
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModel
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
public import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Holomorphic extension over the centres of a compact model

Let `p : E → ℂ ∖ S` be a covering, `X` a compact model (`exists_compact_model`): `ι : E → X` an open
dense embedding onto `q⁻¹(RS ∖ (S ∪ {∞}))`, with `q ∘ ι = p` and charts `chart0 ∘ q` at the points of `E`.
Put `Ω = q⁻¹(ℂ)`.

* `mdiffOn_extend`: a function holomorphic along local sections of `p` (`IsHoloCov`) is holomorphic on
  `range ι` in the charts of `X`;
* `extF c`: the extension of `c` to `X` by `c` on `range ι` and by the limit in the chart at the
  centres; **`mdiffOn_extF`**: if `c` is moreover bounded near `S`, `extF c` is holomorphic on `Ω`
  (Riemann's removable singularity theorem in the chart);
* `eqOn_of_comp_eq`: continuous functions on `Ω` agreeing on `range ι` agree;
* `Cint S p`: the elements of `modAlg S p` integral over `ℂ[t]`; `bddNearS_of_mem_Cint`: they are
  bounded near `S`;
* **`ΨC x : Cint S p →ₐ[ℂ] ℂ`**, `c ↦ extF c x` for `x ∈ Ω`, and its continuity in `x`.
-/

noncomputable section

open Set Topology Filter Metric OnePoint Polynomial StableAdams.AlgebraicPermutativeCategories
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

section Cint

variable (S p) in
/-- **The integral closure of `ℂ[t]` in `modAlg S p`.** -/
def Cint : Subalgebra ℂ (modAlg S p) where
  carrier := {b | (polyB S p).toRingHom.IsIntegralElem b}
  mul_mem' ha hb := RingHom.IsIntegralElem.mul _ ha hb
  add_mem' ha hb := RingHom.IsIntegralElem.add _ ha hb
  algebraMap_mem' c := by
    have : algebraMap ℂ (modAlg S p) c = (polyB S p).toRingHom (Polynomial.C c) := by
      simp [polyB]
    rw [Set.mem_ofPred_eq, this]
    exact (polyB S p).toRingHom.isIntegralElem_map

lemma polyB_mem_Cint (a : ℂ[X]) : polyB S p a ∈ Cint S p :=
  (polyB S p).toRingHom.isIntegralElem_map

/-- Integral elements are bounded near the punctures. -/
theorem bddNearS_of_mem_Cint {b : modAlg S p} (hb : b ∈ Cint S p) :
    BddNearS S p (b : E → ℂ) := by
  obtain ⟨Q, hQ, hQb⟩ := hb
  intro s _
  let ρ : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range Q.natDegree, ‖(Q.coeff i).eval t‖
  have hρ : Continuous ρ := continuous_const.fun_add (continuous_finsetSum _ fun i _ =>
    (Q.coeff i).continuous.norm)
  obtain ⟨B, hB⟩ := (isCompact_closedBall s 1).exists_bound_of_continuousOn hρ.continuousOn
  refine ⟨1, one_pos, B, fun e he => ?_⟩
  let ψ : AffPt ℂ[X] := Polynomial.aeval (p e : ℂ)
  have hψ : ((ψ : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ) =
      (evB (S := S) (p := p) e).toRingHom.comp (polyB S p).toRingHom := by
    refine RingHom.ext fun a => ?_
    change Polynomial.aeval ((p e : ℂ)) a = (evB (S := S) (p := p) e) (polyB S p a)
    rw [evB_apply, polyB_apply, Polynomial.coe_aeval_eq_eval]
  have hroot : (Q.map ((ψ : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ)).eval ((b : E → ℂ) e) = 0 := by
    rw [eval_map, hψ]
    have h1 := congrArg (evB (S := S) (p := p) e).toRingHom hQb
    rw [Polynomial.hom_eval₂, map_zero] at h1
    exact h1
  refine (norm_le_rootBound hQ ψ hroot).trans ?_
  have h2 : rootBound Q ψ = ρ (p e) := by
    simp only [rootBound, ρ, ψ, Polynomial.coe_aeval_eq_eval]
  rw [h2]
  have h3 := hB (p e) (by rw [mem_closedBall, dist_eq_norm]; exact he.le)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h3)

end Cint

section model

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → RS} {ι : E → X}

/-- The extension of `c` by zero off `range ι`. -/
def ext0 (ι : E → X) (c : E → ℂ) : X → ℂ := Function.extend ι c 0

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
lemma ext0_apply (hι : IsOpenEmbedding ι) (c : E → ℂ) (e : E) : ext0 ι c (ι e) = c e :=
  hι.injective.extend_apply _ _ _

variable (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (hι : IsOpenEmbedding ι)
  (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS))
  (hch : ∀ e y, y ∈ (chartAt ℂ (ι e)).source → q y ∈ range ((↑) : ℂ → RS) ∧
    chartAt ℂ (ι e) y = chart0 (q y))

omit [T2Space X] in
include hι hqι hch in
/-- Functions holomorphic along local sections are holomorphic on `range ι`. -/
theorem mdiffOn_extend {c : E → ℂ} (hc : IsHoloCov p c) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ext0 ι c) (range ι) := by
  classical
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  rintro _ ⟨e₀, rfl⟩
  have : Nonempty E := ⟨e₀⟩
  set x := ι e₀
  set ce := chartAt ℂ x
  have hea : ce ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
  have hro : IsOpen (range ι) := hι.isOpen_range
  set V := ce.target ∩ ce.symm ⁻¹' range ι
  have hVo : IsOpen V := ce.isOpen_inter_preimage_symm hro
  let sec : ℂ → E := fun t => Function.invFun ι (ce.symm t)
  have hsec : ∀ t ∈ V, ι (sec t) = ce.symm t := fun t ht => Function.invFun_eq ht.2
  have hsc : ContinuousOn sec V := by
    rw [hι.isInducing.continuousOn_iff]
    exact (ce.continuousOn_symm.mono inter_subset_left).congr fun t ht => hsec t ht
  have hps : ∀ t ∈ V, ((p (sec t) : ℂ)) = t := by
    intro t ht
    have h1 := (hch e₀ (ce.symm t) (ce.map_target ht.1)).2
    rw [ce.right_inv ht.1, ← hsec t ht, hqι, chart0_coe] at h1
    exact h1.symm
  have hd : DifferentiableOn ℂ (c ∘ sec) V := hc V sec hVo hsc hps
  have hd' : DifferentiableOn ℂ (ext0 ι c ∘ ce.symm) (ce '' (ce.source ∩ range ι)) := by
    rw [ce.image_source_inter_eq']
    refine hd.congr fun t ht => ?_
    simp only [Function.comp_apply]
    rw [← hsec t ht, ext0_apply hι]
  have hm := (mdiffOn_iff_chart hea (inter_subset_left : ce.source ∩ range ι ⊆ ce.source)).2 hd'
  have hxs : x ∈ ce.source ∩ range ι := ⟨mem_chart_source ℂ x, e₀, rfl⟩
  exact ((hm x hxs).mdifferentiableAt ((ce.open_source.inter hro).mem_nhds hxs)).mdifferentiableWithinAt

/-- **The extension**: `c` on `range ι`, the chart limit at the other points. -/
def extF (ι : E → X) (c : E → ℂ) (x : X) : ℂ :=
  open Classical in
  if x ∈ range ι then ext0 ι c x
  else limUnder (𝓝[≠] (chartAt ℂ x x)) (ext0 ι c ∘ (chartAt ℂ x).symm)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
include hι in
lemma extF_apply (c : E → ℂ) (e : E) : extF ι c (ι e) = c e := by
  classical
  rw [extF, ite_eq_left_iff.2 (fun h => absurd ⟨e, rfl⟩ h), ext0_apply hι]

variable (hfib : ∀ y, (q ⁻¹' {y}).Finite) (hrange : range ι = q ⁻¹' (BS S)ᶜ)

include hq hι hqι hch hfib hrange in
/-- **Holomorphic extension over the centres.** -/
theorem mdiffOn_extF {c : E → ℂ} (hc : IsHoloCov p c) (hb : BddNearS S p c) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extF ι c) (q ⁻¹' range ((↑) : ℂ → RS)) := by
  classical
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  have hro : IsOpen (range ι) := hι.isOpen_range
  have hA := mdiffOn_extend hι hqι hch hc
  intro x hx
  by_cases hxr : x ∈ range ι
  · have heq : extF ι c =ᶠ[𝓝 x] ext0 ι c := by
      filter_upwards [hro.mem_nhds hxr] with y hy
      simp [extF, hy]
    exact ((hA x hxr).mdifferentiableAt (hro.mem_nhds hxr)).congr_of_eventuallyEq
      heq |>.mdifferentiableWithinAt
  -- `x` is a centre over some `s ∈ S`
  obtain ⟨s, hsx⟩ := hx
  have hsS : s ∈ S := by
    by_contra hns
    apply hxr
    rw [hrange]
    intro hb'
    rcases hb' with ⟨s', hs', hss⟩ | hinf
    · rw [← hsx] at hss
      exact hns (OnePoint.coe_injective hss ▸ hs')
    · rw [← hsx] at hinf
      exact OnePoint.coe_ne_infty s hinf
  obtain ⟨δ, hδ, B, hB⟩ := hb s hsS
  set e := chartAt ℂ x
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
  set w₀ := e x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  -- the finite set of centres
  set Cn := q ⁻¹' (((↑) : ℂ → RS) '' (↑S : Set ℂ))
  have hCn : Cn.Finite := by
    have : Cn = ⋃ y ∈ ((↑) : ℂ → RS) '' (↑S : Set ℂ), q ⁻¹' {y} := by
      ext z; simp [Cn, eq_comm]
    rw [this]
    exact ((S.finite_toSet).image _).biUnion fun y _ => hfib y
  have hCo : IsOpen ((Cn \ {x})ᶜ) := (hCn.subset sdiff_subset).isClosed.isOpen_compl
  have hΩo : IsOpen (q ⁻¹' range ((↑) : ℂ → RS)) := isOpen_range_coe.preimage hq.continuous
  have hTc : ContinuousOn (fun y => chart0 (q y)) (q ⁻¹' range ((↑) : ℂ → RS)) := by
    intro y hy
    have h1 : q y ∈ chart0.source := by rw [chart0_source]; exact hy
    exact ((chart0.continuousAt h1).comp hq.continuous.continuousAt).continuousWithinAt
  set N := e.source ∩ (Cn \ {x})ᶜ ∩ ((q ⁻¹' range ((↑) : ℂ → RS)) ∩
    (fun y => chart0 (q y)) ⁻¹' ball s δ)
  have hNo : IsOpen N := (e.open_source.inter hCo).inter (hTc.isOpen_inter_preimage hΩo isOpen_ball)
  have hxN : x ∈ N := ⟨⟨hxe, fun h => h.2 rfl⟩, ⟨s, hsx⟩, by
    simp only [mem_preimage, mem_ball, dist_self, ← hsx, chart0_coe]; exact hδ⟩
  have hNr : ∀ y ∈ N, y ≠ x → y ∈ range ι := by
    intro y hy hyx
    rw [hrange]
    intro hb'
    rcases hb' with ⟨s', hs', hss⟩ | hinf
    · exact hy.1.2 ⟨⟨s', hs', hss⟩, hyx⟩
    · obtain ⟨z, hz⟩ := hy.2.1
      rw [← hz] at hinf
      exact OnePoint.coe_ne_infty z hinf
  have hNB : ∀ y ∈ N, y ∈ range ι → ‖ext0 ι c y‖ ≤ B := by
    rintro _ hy ⟨e', rfl⟩
    rw [ext0_apply hι]
    refine hB e' ?_
    have := hy.2.2
    simp only [mem_preimage, mem_ball, dist_eq_norm, hqι, chart0_coe] at this
    exact this
  -- the chart picture
  set U := e.target ∩ e.symm ⁻¹' N
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm hNo
  have hw₀U : w₀ ∈ U := ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hxN⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo w₀ hw₀U
  set f := ext0 ι c ∘ e.symm
  have hd0 : DifferentiableOn ℂ f (e '' (e.source ∩ range ι)) :=
    (mdiffOn_iff_chart hea (inter_subset_left : e.source ∩ range ι ⊆ e.source)).1
      (hA.mono inter_subset_right)
  have hsub : ball w₀ r \ {w₀} ⊆ e '' (e.source ∩ range ι) := by
    intro w hw
    have hwU := hball hw.1
    refine ⟨e.symm w, ⟨e.map_target hwU.1, hNr _ hwU.2 fun h => hw.2 ?_⟩, e.right_inv hwU.1⟩
    exact mem_singleton_iff.2 (by rw [← e.right_inv hwU.1, h])
  have hd : DifferentiableOn ℂ f (ball w₀ r \ {w₀}) := hd0.mono hsub
  have hbdd : BddAbove (norm ∘ f '' (ball w₀ r \ {w₀})) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwU := hball hw.1
    obtain ⟨y, hy, hyw⟩ := hsub hw
    exact hNB _ hwU.2 (by rw [← hyw, e.left_inv hy.1]; exact hy.2)
  have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds w₀ hr) hd hbdd
  have hFe : ∀ w ∈ ball w₀ r, (extF ι c ∘ e.symm) w =
      Function.update f w₀ (limUnder (𝓝[≠] w₀) f) w := by
    intro w hw
    by_cases hww : w = w₀
    · subst hww
      simp only [Function.comp_apply, Function.update_self, f]
      rw [e.left_inv hxe, extF, ite_eq_right hxr]
    · rw [Function.update_of_ne hww]
      have hwU := hball hw
      have hyr : e.symm w ∈ range ι := hNr _ hwU.2 fun h => hww (by rw [← e.right_inv hwU.1, h])
      simp [extF, hyr, f]
  have hFd : DifferentiableOn ℂ (extF ι c ∘ e.symm) (ball w₀ r) := hrem.congr hFe
  set s' := e.source ∩ e ⁻¹' ball w₀ r
  have himg : e '' s' = ball w₀ r := by
    rw [e.image_source_inter_eq']
    ext w
    constructor
    · rintro ⟨hwt, hw⟩
      rw [mem_preimage, mem_preimage, e.right_inv hwt] at hw; exact hw
    · intro hw
      refine ⟨(hball hw).1, ?_⟩
      rw [mem_preimage, mem_preimage, e.right_inv (hball hw).1]; exact hw
  have hm := (mdiffOn_iff_chart hea (inter_subset_left : s' ⊆ e.source)).2 (by rw [himg]; exact hFd)
  have hxs' : x ∈ s' := ⟨hxe, mem_preimage.2 (mem_ball_self hr)⟩
  exact ((hm x hxs').mdifferentiableAt ((e.isOpen_inter_preimage isOpen_ball).mem_nhds hxs')).mdifferentiableWithinAt

end model

end Artin

end StableAdams.EtaleHomotopyType
