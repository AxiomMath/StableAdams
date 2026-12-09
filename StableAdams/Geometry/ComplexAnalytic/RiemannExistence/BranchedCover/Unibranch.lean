module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelPoints
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unibranch lemmas

* `isPreconnected_ball_diff`: punctured discs in `ℂ` are preconnected (images of half-planes under
  `w ↦ c + exp w`);
* `natCard_fibre_eq`: the fibres of a covering over a preconnected base have the same cardinality;
* `unibranch_of_isLocalHomeomorph`: unibranch transfers along local homeomorphisms;
* **`unibranch_Ωq`**: the part `Ω = q⁻¹(ℂ)` of a compact model is unibranch at the points over `S`
  (small chart discs, punctured at the centre).
-/

noncomputable section

open Set Topology Filter Metric OnePoint StableAdams.AlgebraicPermutativeCategories
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Punctured discs are preconnected.** -/
lemma isPreconnected_ball_diff (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball c r \ {c}) := by
  have : ball c r \ {c} = (fun w : ℂ => c + Complex.exp w) '' {w : ℂ | w.re < Real.log r} := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      have hne : z - c ≠ 0 := sub_ne_zero.2 hzc
      refine ⟨Complex.log (z - c), ?_, by simp [Complex.exp_log hne]⟩
      change (Complex.log (z - c)).re < Real.log r
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.2 hne) (by rwa [mem_ball, dist_eq_norm] at hz)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact (Real.lt_log_iff_exp_lt hr).1 hw
      · simp [Complex.exp_ne_zero]
  rw [this]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ (by fun_prop)

/-- **Fibres of a covering over a preconnected base have constant cardinality.** -/
theorem natCard_fibre_eq {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : E → Y} (hf : IsCoveringMap f) (y y' : Y) :
    Nat.card (f ⁻¹' {y}) = Nat.card (f ⁻¹' {y'}) := by
  have hlc : IsLocallyConstant fun y : Y => Nat.card (f ⁻¹' {y}) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x
    filter_upwards [hUo.mem_nhds hxU] with y hy
    have key : ∀ z ∈ U, Nat.card (f ⁻¹' {z}) = Nat.card (f ⁻¹' {x}) := by
      intro z hz
      refine Nat.card_congr
        { toFun := fun e => (H ⟨e.1, show f e.1 ∈ U by rw [e.2]; exact hz⟩).2
          invFun := fun i => ⟨(H.symm (⟨z, hz⟩, i)).1, by
            have := hH (H.symm (⟨z, hz⟩, i))
            rw [Homeomorph.apply_symm_apply] at this
            exact this.symm⟩
          left_inv := fun e => by
            apply Subtype.ext
            change (H.symm (⟨z, hz⟩, (H ⟨e.1, _⟩).2)).1 = e.1
            have h1 : (H ⟨e.1, show f e.1 ∈ U by rw [e.2]; exact hz⟩).1 = ⟨z, hz⟩ := by
              apply Subtype.ext
              rw [hH]
              exact e.2
            rw [← h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
          right_inv := fun i => by
            simp only
            rw [show (⟨(H.symm (⟨z, hz⟩, i)).1, _⟩ : f ⁻¹' U) = H.symm (⟨z, hz⟩, i) from rfl,
              Homeomorph.apply_symm_apply] }
    rw [key y hy, key x hxU]
  exact hlc.apply_eq_of_preconnectedSpace y y'

/-- **Unibranch transfers along local homeomorphisms.** -/
theorem unibranch_of_isLocalHomeomorph {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {f : P → Y} (hf : IsLocalHomeomorph f) {O : Set Y} {x : P}
    (hub : ∀ U ∈ 𝓝 (f x), ∃ V ∈ 𝓝 (f x), V ⊆ U ∧ IsPreconnected (V ∩ O)) :
    ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ f ⁻¹' O) := by
  intro U hU
  obtain ⟨e, hxe, rfl⟩ := hf x
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := mem_nhds_iff.1 hU
  set U' := U₀ ∩ e.source
  have hU'o : IsOpen U' := hU₀o.inter e.open_source
  have himg : e '' U' ∈ 𝓝 (e x) :=
    (e.isOpen_image_of_subset_source hU'o inter_subset_right).mem_nhds ⟨x, ⟨hxU₀, hxe⟩, rfl⟩
  obtain ⟨V', hV', hV'sub, hV'c⟩ := hub _ himg
  refine ⟨U' ∩ e ⁻¹' V', inter_mem (hU'o.mem_nhds ⟨hxU₀, hxe⟩)
    (e.continuousAt hxe |>.preimage_mem_nhds hV'), fun y hy => hU₀U hy.1.1, ?_⟩
  have heq : (U' ∩ e ⁻¹' V') ∩ e ⁻¹' O = e.symm '' (V' ∩ O) := by
    ext y
    constructor
    · rintro ⟨⟨hyU, hyV⟩, hyO⟩
      exact ⟨e y, ⟨hyV, hyO⟩, e.left_inv hyU.2⟩
    · rintro ⟨v, ⟨hvV, hvO⟩, rfl⟩
      obtain ⟨y, hyU, rfl⟩ := hV'sub hvV
      rw [e.left_inv hyU.2]
      exact ⟨⟨hyU, hvV⟩, hvO⟩
  rw [heq]
  refine hV'c.image _ (e.continuousOn_symm.mono fun v hv => ?_)
  obtain ⟨y, hyU, rfl⟩ := hV'sub hv.1
  exact e.map_source hyU.2

section model

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] {q : X → RS} {ι : E → X}

/-- `ι`, corestricted to `Ω`. -/
def ιΩ (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS)) (e : E) : Ωq q := ⟨ι e, range_subset_Ωq hqι ⟨e, rfl⟩⟩

omit [T2Space X] [ChartedSpace ℂ X] in
lemma isOpenEmbedding_ιΩ (hι : Topology.IsOpenEmbedding ι) (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS)) :
    Topology.IsOpenEmbedding (ιΩ hqι) := by
  have hr : range (ιΩ hqι) = Subtype.val ⁻¹' range ι := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨e, he⟩; exact ⟨e, congrArg Subtype.val he⟩
    · rintro ⟨e, he⟩; exact ⟨e, Subtype.ext he⟩
  refine ⟨hι.isEmbedding.codRestrict _ _, ?_⟩
  rw [hr]
  exact hι.isOpen_range.preimage continuous_subtype_val

omit [T2Space X] [ChartedSpace ℂ X] in
lemma range_ιΩ (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS)) (hrange : range ι = q ⁻¹' (BS S)ᶜ) :
    range (ιΩ hqι) = (fun x : Ωq q => chart0 (q x)) ⁻¹' (↑S : Set ℂ)ᶜ := by
  ext x
  obtain ⟨z, hz⟩ := x.2
  have hT : chart0 (q x.1) = z := by rw [← hz, chart0_coe]
  simp only [mem_preimage, mem_compl_iff, Finset.mem_coe]
  rw [hT]
  constructor
  · rintro ⟨e, he⟩ hzS
    have hxr : x.1 ∈ range ι := ⟨e, congrArg Subtype.val he⟩
    rw [hrange, mem_preimage, ← hz] at hxr
    exact hxr (Or.inl ⟨z, hzS, rfl⟩)
  · intro hzS
    have hxr : x.1 ∈ range ι := by
      rw [hrange, mem_preimage, ← hz]
      rintro (⟨z', hz', hzz⟩ | hinf)
      · exact hzS (OnePoint.coe_injective hzz ▸ hz')
      · exact OnePoint.coe_ne_infty z hinf
    obtain ⟨e, he⟩ := hxr
    exact ⟨e, Subtype.ext he⟩

omit [T2Space X] [ChartedSpace ℂ X] in
lemma dense_range_ιΩ (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS)) (hdense : Dense (range ι))
    (hΩo : IsOpen (Ωq q)) : Dense (range (ιΩ hqι)) := by
  have : range (ιΩ hqι) = Subtype.val ⁻¹' range ι := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨e, he⟩; exact ⟨e, congrArg Subtype.val he⟩
    · rintro ⟨e, he⟩; exact ⟨e, Subtype.ext he⟩
  rw [this]
  exact hdense.preimage hΩo.isOpenMap_subtype_val

/-- **The compact model is unibranch at its centres.** -/
theorem unibranch_Ωq (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS))
    (hfib : ∀ y, (q ⁻¹' {y}).Finite) (hrange : range ι = q ⁻¹' (BS S)ᶜ) (x : Ωq q)
    (hx : chart0 (q x) ∈ (↑S : Set ℂ)) :
    ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range (ιΩ hqι)) := by
  classical
  intro U hU
  rw [nhds_subtype] at hU
  obtain ⟨U₀, hU₀, hU₀U⟩ := Filter.mem_comap.1 hU
  have hΩo : IsOpen (Ωq q) := isOpen_range_coe.preimage hq.continuous
  set e := chartAt ℂ x.1
  have hxe : x.1 ∈ e.source := mem_chart_source ℂ x.1
  set Cn := q ⁻¹' (((↑) : ℂ → RS) '' (↑S : Set ℂ))
  have hCn : Cn.Finite := by
    have : Cn = ⋃ y ∈ ((↑) : ℂ → RS) '' (↑S : Set ℂ), q ⁻¹' {y} := by
      ext z; simp [Cn, eq_comm]
    rw [this]
    exact ((S.finite_toSet).image _).biUnion fun y _ => hfib y
  have hxC : x.1 ∈ Cn := by
    obtain ⟨z, hz⟩ := x.2
    refine ⟨z, ?_, hz⟩
    have : chart0 (q x.1) = z := by rw [← hz, chart0_coe]
    rw [← this]; exact hx
  have hCo : IsOpen ((Cn \ {x.1})ᶜ) := (hCn.subset sdiff_subset).isClosed.isOpen_compl
  set N := e.source ∩ (Cn \ {x.1})ᶜ ∩ (Ωq q ∩ interior U₀)
  have hNo : IsOpen N := (e.open_source.inter hCo).inter (hΩo.inter isOpen_interior)
  have hxN : x.1 ∈ N := ⟨⟨hxe, fun h => h.2 rfl⟩, x.2, mem_interior_iff_mem_nhds.2 hU₀⟩
  set U' := e.target ∩ e.symm ⁻¹' N
  have hU'o : IsOpen U' := e.isOpen_inter_preimage_symm hNo
  have hexU : e x.1 ∈ U' := ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hxN⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU'o _ hexU
  set Vx := e.symm '' ball (e x.1) r
  have hVxo : IsOpen Vx := e.symm.isOpen_image_of_subset_source isOpen_ball (fun w hw => (hball hw).1)
  have hxVx : x.1 ∈ Vx := ⟨e x.1, mem_ball_self hr, e.left_inv hxe⟩
  refine ⟨Subtype.val ⁻¹' Vx, (hVxo.preimage continuous_subtype_val).mem_nhds hxVx,
    fun y hy => hU₀U ?_, ?_⟩
  · obtain ⟨w, hw, hwy⟩ := hy
    have := (hball hw).2.2.2
    rw [hwy] at this
    exact show y.1 ∈ U₀ from interior_subset this
  · have heq : Subtype.val '' (Subtype.val ⁻¹' Vx ∩ range (ιΩ hqι)) = e.symm '' (ball (e x.1) r \ {e x.1}) := by
      ext y
      constructor
      · rintro ⟨y, ⟨⟨w, hw, hwy⟩, ⟨e', he'⟩⟩, rfl⟩
        refine ⟨w, ⟨hw, fun hwx => ?_⟩, hwy⟩
        have h1 : y.1 = x.1 := by
          rw [← hwy, mem_singleton_iff.1 hwx, e.left_inv hxe]
        have h2 : y.1 ∈ range ι := ⟨e', congrArg Subtype.val he'⟩
        rw [h1, hrange, mem_preimage] at h2
        obtain ⟨z, hz, hzx⟩ := hxC
        exact h2 (Or.inl ⟨z, hz, hzx⟩)
      · rintro ⟨w, ⟨hw, hwx⟩, rfl⟩
        have hwN := (hball hw).2
        have hΩ : e.symm w ∈ Ωq q := hwN.2.1
        refine ⟨⟨e.symm w, hΩ⟩, ⟨⟨w, hw, rfl⟩, ?_⟩, rfl⟩
        have hne : e.symm w ≠ x.1 := fun h => hwx (mem_singleton_iff.2 (by rw [← h, e.right_inv (hball hw).1]))
        have hr' : e.symm w ∈ range ι := by
          rw [hrange, mem_preimage]
          rintro (⟨z, hz, hzw⟩ | hinf)
          · exact hwN.1.2 ⟨⟨z, hz, hzw⟩, hne⟩
          · obtain ⟨z, hz⟩ := hΩ
            rw [← hz] at hinf
            exact OnePoint.coe_ne_infty z hinf
        obtain ⟨e', he'⟩ := hr'
        exact ⟨e', Subtype.ext he'⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, heq]
    refine (isPreconnected_ball_diff _ hr).image _ (e.continuousOn_symm.mono fun w hw => (hball hw.1).1)

end model

end Artin

end StableAdams.EtaleHomotopyType
