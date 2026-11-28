module

public import StableAdams.Topology.Covering.PuncturedPlane.PuncturedDiscConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Covering.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ArbitraryCovering
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unibranch fibres from preconnected branch germs

The singular dévissage: the reference fibre of an elementary fibration of a normal surface is unibranch over the
branch points, so `exists_homeomorph_extension` extends its trivialization to the full fibres.

* **`preconn_preimage_deform'`**: the preimage of a deformation target `S` under a covering is preconnected as soon
  as it lies in some preconnected set;
* **`preconn_preimage_punct'`**: the same for the punctured-disc radial deformation;
* **`unibranch_of_branch_germs`**: let `κ : Y → ℂ` be a closed map with finite fibres from a Hausdorff space,
  a covering over the complement of a finite set `B`. If every neighbourhood of a point `e` over `B` contains a
  preconnected set `Q ⊆ κ⁻¹(Bᶜ)` that contains all points of `κ⁻¹(Bᶜ)` near `e`, then `e` is unibranch: it has a
  basis of neighbourhoods `V` with `V ∩ κ⁻¹(Bᶜ)` preconnected.
-/

noncomputable section

open Set Topology unitInterval Metric

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B}

/-- **Preimages of deformation targets inside preconnected sets are preconnected.** -/
theorem preconn_preimage_deform' (cov : IsCoveringMap q) (H : C(I × B, B))
    (h0 : ∀ z, H (0, z) = z) (S : Set B) (hS : ∀ z ∈ S, ∀ t, H (t, z) ∈ S) (h1 : ∀ z, H (1, z) ∈ S)
    (Q : Set E) (hQ : IsPreconnected Q) (hSQ : q ⁻¹' S ⊆ Q) : IsPreconnected (q ⁻¹' S) := by
  let H' : C(I × E, B) := ⟨fun x => H (x.1, q x.2),
    H.continuous.comp (continuous_fst.prodMk (cov.continuous.comp continuous_snd))⟩
  let L := cov.liftHomotopy H' (ContinuousMap.id E) (fun e => h0 (q e))
  have hL : ∀ t e, q (L (t, e)) = H (t, q e) := fun t e => congrFun (cov.liftHomotopy_lifts _ _ _) (t, e)
  have hL0 : ∀ e, L (0, e) = e := fun e => cov.liftHomotopy_zero _ _ _ e
  set A := (fun e => L (1, e)) '' Q
  have hA : IsPreconnected A :=
    hQ.image _ (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hAS : A ⊆ q ⁻¹' S := by
    rintro _ ⟨e, -, rfl⟩
    show q (L (1, e)) ∈ S
    rw [hL]; exact h1 _
  by_cases hne : (q ⁻¹' S).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; exact isPreconnected_empty
  obtain ⟨e₀, he₀⟩ := hne
  let s : q ⁻¹' S → Set E := fun y => A ∪ range fun t : I => L (t, y.1)
  have hs : ∀ y, IsPreconnected (s y) := fun y =>
    hA.union (L (1, y.1)) ⟨y.1, hSQ y.2, rfl⟩ ⟨1, rfl⟩
      (isPreconnected_range (L.continuous.comp (continuous_id.prodMk continuous_const)))
  have hcover : q ⁻¹' S = ⋃ y, s y := by
    ext e
    constructor
    · intro he
      exact mem_iUnion.2 ⟨⟨e, he⟩, Or.inr ⟨0, hL0 e⟩⟩
    · intro he
      obtain ⟨y, hy⟩ := mem_iUnion.1 he
      rcases hy with hy | ⟨t, rfl⟩
      · exact hAS hy
      · show q (L (t, y.1)) ∈ S
        rw [hL]; exact hS _ y.2 t
  rw [hcover]
  exact isPreconnected_iUnion ⟨L (1, e₀), mem_iInter.2 fun y => Or.inl ⟨e₀, hSQ he₀, rfl⟩⟩ hs

/-- **Small punctured discs, inside a preconnected set.** -/
theorem preconn_preimage_punct' {d : ℂ} {ρ ε : ℝ} (hε : 0 < ε) {q : E → punct d ρ} (cov : IsCoveringMap q)
    (Q : Set E) (hQ : IsPreconnected Q) (hSQ : q ⁻¹' {z | ‖z.1 - d‖ < ε} ⊆ Q) :
    IsPreconnected (q ⁻¹' {z | ‖z.1 - d‖ < ε}) := by
  have hr : 0 < ε / 2 := half_pos hε
  refine preconn_preimage_deform' cov (radialH d ρ (ε / 2) hr) (fun z => ?_) _ (fun z hz t => ?_)
    (fun z => ?_) Q hQ hSQ
  · apply Subtype.ext
    show d + ((radS d (ε / 2) 0 z.1 : ℝ) : ℂ) * (z.1 - d) = z.1
    simp [radS]
  · have hp := radS_pos hr t z.2.1
    show ‖(d + ((radS d (ε / 2) t z.1 : ℝ) : ℂ) * (z.1 - d)) - d‖ < ε
    rw [norm_radial d _ t z.1 hp.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (radS_le_one _ _)) hz
  · have hp := radS_pos hr 1 z.2.1
    show ‖(d + ((radS d (ε / 2) 1 z.1 : ℝ) : ℂ) * (z.1 - d)) - d‖ < ε
    rw [norm_radial d _ 1 z.1 hp.le]
    have : radS d (ε / 2) 1 z.1 = min 1 (ε / 2 / ‖z.1 - d‖) := by simp [radS]
    rw [this]
    have hz := z.2.1
    calc min 1 (ε / 2 / ‖z.1 - d‖) * ‖z.1 - d‖ ≤ (ε / 2 / ‖z.1 - d‖) * ‖z.1 - d‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = ε / 2 := div_mul_cancel₀ _ hz.ne'
      _ < ε := half_lt_self hε

/-- A closed map with finite fibres sends small neighbourhoods of a value into any open set containing its
fibre. -/
lemma exists_ball_preimage_subset {Y : Type*} [TopologicalSpace Y] {κ : Y → ℂ} (hcl : IsClosedMap κ) {b : ℂ}
    {G : Set Y} (hG : IsOpen G) (hbG : κ ⁻¹' {b} ⊆ G) : ∃ ε > 0, κ ⁻¹' ball b ε ⊆ G := by
  have hZ : IsClosed (κ '' Gᶜ) := hcl _ hG.isClosed_compl
  have hb : b ∉ κ '' Gᶜ := by
    rintro ⟨y, hy, hyb⟩
    exact hy (hbG hyb)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl b hb
  refine ⟨ε, hε, fun y hy => ?_⟩
  by_contra hyG
  exact hball hy ⟨y, hyG, rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {κ : Y → ℂ} {Bs : Set ℂ}

set_option maxHeartbeats 1600000 in
/-- **Unibranch points from preconnected branch germs.** -/
theorem unibranch_of_branch_germs (hκ : Continuous κ) (hcl : IsClosedMap κ) (hfin : ∀ z, (κ ⁻¹' {z}).Finite)
    (hBs : Bs.Finite) (hcov : IsCoveringMapOn κ Bsᶜ)
    (hgerm : ∀ e, κ e ∈ Bs → ∀ U ∈ 𝓝 e, ∃ U' ∈ 𝓝 e, ∃ Q ⊆ κ ⁻¹' Bsᶜ, IsPreconnected Q ∧
      U' ∩ κ ⁻¹' Bsᶜ ⊆ Q ∧ Q ⊆ U)
    (e : Y) (he : κ e ∈ Bs) (U : Set Y) (hU : U ∈ 𝓝 e) :
    ∃ V ∈ 𝓝 e, V ⊆ U ∧ IsPreconnected (V ∩ κ ⁻¹' Bsᶜ) := by
  classical
  set b := κ e
  obtain ⟨W, hW, hdisj⟩ := (hfin b).t2_separation
  set F := κ ⁻¹' {b}
  have heF : e ∈ F := rfl
  -- open sets around the fibre
  have hWo : IsOpen (⋃ a ∈ F, W a) := isOpen_biUnion fun a _ => (hW a).2
  have hWF : F ⊆ ⋃ a ∈ F, W a := fun a ha => mem_biUnion ha (hW a).1
  obtain ⟨U₀, hU₀U, hU₀o, heU₀⟩ := mem_nhds_iff.1 hU
  set G₁ := U₀ ∪ ⋃ a ∈ F \ {e}, W a
  have hG₁o : IsOpen G₁ := hU₀o.union (isOpen_biUnion fun a _ => (hW a).2)
  have hG₁F : F ⊆ G₁ := fun a ha => by
    by_cases hae : a = e
    · exact Or.inl (hae ▸ heU₀)
    · exact Or.inr (mem_biUnion ⟨ha, hae⟩ (hW a).1)
  have hBo : IsOpen (Bs \ {b})ᶜ := (hBs.subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_ball_preimage_subset hcl hWo hWF
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_ball_preimage_subset hcl hG₁o hG₁F
  obtain ⟨ε₃, hε₃, h₃⟩ := Metric.isOpen_iff.1 hBo b (fun h => h.2 rfl)
  set ε := min ε₁ (min ε₂ ε₃)
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  have hεb : ball b ε ⊆ ball b ε₁ ∩ ball b ε₂ ∩ ball b ε₃ := fun z hz =>
    ⟨⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz⟩,
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz⟩
  -- the piece of `e`
  set P := W e ∩ κ ⁻¹' ball b ε
  have hPo : IsOpen P := (hW e).2.inter (isOpen_ball.preimage hκ)
  have heP : e ∈ P := ⟨(hW e).1, Set.mem_preimage.2 (mem_ball_self hε)⟩
  have hPU : P ⊆ U₀ := by
    intro y hy
    rcases h₂ (hεb hy.2).1.2 with h | h
    · exact h
    · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 h
      exact absurd (Set.disjoint_left.1 (hdisj heF ha.1 (Ne.symm ha.2)) hy.1 hya) not_false
  obtain ⟨U', hU', Q, hQB, hQc, hU'Q, hQP⟩ := hgerm e he P (hPo.mem_nhds heP)
  obtain ⟨U'₀, hU'₀U', hU'₀o, heU'₀⟩ := mem_nhds_iff.1 hU'
  set G₂ := U'₀ ∪ ⋃ a ∈ F \ {e}, W a
  have hG₂o : IsOpen G₂ := hU'₀o.union (isOpen_biUnion fun a _ => (hW a).2)
  have hG₂F : F ⊆ G₂ := fun a ha => by
    by_cases hae : a = e
    · exact Or.inl (hae ▸ heU'₀)
    · exact Or.inr (mem_biUnion ⟨ha, hae⟩ (hW a).1)
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_ball_preimage_subset hcl hG₂o hG₂F
  set ε' := min ε ε₄
  have hε' : 0 < ε' := lt_min hε hε₄
  set V := W e ∩ κ ⁻¹' ball b ε'
  have hVo : IsOpen V := (hW e).2.inter (isOpen_ball.preimage hκ)
  have heV : e ∈ V := ⟨(hW e).1, Set.mem_preimage.2 (mem_ball_self hε')⟩
  have hVP : V ⊆ P := fun y hy => ⟨hy.1, Set.mem_preimage.2 (ball_subset_ball (min_le_left _ _) (Set.mem_preimage.1 hy.2))⟩
  have hVU' : V ⊆ U' := by
    intro y hy
    rcases h₄ (Set.mem_preimage.2 (ball_subset_ball (min_le_right _ _) (Set.mem_preimage.1 hy.2))) with h | h
    · exact hU'₀U' h
    · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 h
      exact absurd (Set.disjoint_left.1 (hdisj heF ha.1 (Ne.symm ha.2)) hy.1 hya) not_false
  refine ⟨V, hVo.mem_nhds heV, hVP.trans (hPU.trans hU₀U), ?_⟩
  -- the covering over the punctured disc
  have hpsub : punct b ε ⊆ Bsᶜ := fun z hz hzB => by
    have hzb : z ≠ b := fun h => by
      have h1 := hz.1
      rw [h, sub_self, norm_zero] at h1
      exact lt_irrefl _ h1
    have : z ∈ ball b ε₃ := (hεb (show z ∈ ball b ε from by rw [mem_ball, dist_eq_norm]; exact hz.2)).2
    exact h₃ this ⟨hzB, hzb⟩
  have hcov' : IsCoveringMap ((punct b ε).restrictPreimage κ) :=
    (hcov.mono hpsub).isCoveringMap_restrictPreimage
  have hfin' : ∀ z, ((punct b ε).restrictPreimage κ ⁻¹' {z}).Finite := fun z =>
    ((hfin z.1).preimage Subtype.val_injective.injOn).subset fun y hy => by
      have := congrArg Subtype.val hy; exact this
  set C : Set (κ ⁻¹' punct b ε) := {y | y.1 ∈ W e}
  have hCc : IsClopen C := by
    refine ⟨?_, (hW e).2.preimage continuous_subtype_val⟩
    have : Cᶜ = {y : κ ⁻¹' punct b ε | y.1 ∈ ⋃ a ∈ F \ {e}, W a} := by
      ext y
      constructor
      · intro hy
        have hyb : κ y.1 ∈ ball b ε := by rw [mem_ball, dist_eq_norm]; exact y.2.2
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (h₁ (hεb hyb).1.1)
        refine mem_iUnion₂.2 ⟨a, ⟨ha, fun h => hy (by
          have h' := Set.mem_singleton_iff.1 h
          show y.1 ∈ W e
          rw [← h']; exact hya)⟩, hya⟩
      · intro hy hyC
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
        exact Set.disjoint_left.1 (hdisj heF ha.1 (Ne.symm ha.2)) hyC hya
    rw [← isOpen_compl_iff, this]
    exact (isOpen_biUnion fun a _ => (hW a).2).preimage continuous_subtype_val
  obtain ⟨hGcov, -⟩ := StableAdams.EtaleHomotopyType.Artin.isCoveringMap_restrict_isClopen hcov' hfin' hCc
  set ι : C → Y := fun x => x.1.1
  have hι : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  set G := fun x : C => (punct b ε).restrictPreimage κ x
  have hQ' : IsPreconnected (ι ⁻¹' Q) := by
    have himg : ι '' (ι ⁻¹' Q) = Q := by
      refine image_preimage_eq_of_subset fun y hy => ?_
      have hyP := hQP hy
      have hyB := hQB hy
      have hyb : κ y ≠ b := fun h => hyB (h ▸ he)
      have hyp : κ y ∈ punct b ε := ⟨norm_pos_iff.2 (sub_ne_zero.2 hyb), by
        have := hyP.2; rwa [mem_preimage, mem_ball, dist_eq_norm] at this⟩
      exact ⟨⟨⟨y, hyp⟩, hyP.1⟩, rfl⟩
    rw [← hι.isInducing.isPreconnected_image, himg]; exact hQc
  have hsub : G ⁻¹' {z | ‖z.1 - b‖ < ε'} ⊆ ι ⁻¹' Q := by
    intro x hx
    have hxV : ι x ∈ V := ⟨x.2, by
      show κ x.1.1 ∈ ball b ε'
      rw [mem_ball, dist_eq_norm]; exact hx⟩
    exact hU'Q ⟨hVU' hxV, hpsub x.1.2⟩
  have hmain := preconn_preimage_punct' hε' hGcov (ι ⁻¹' Q) hQ' hsub
  have himgV : ι '' (G ⁻¹' {z | ‖z.1 - b‖ < ε'}) = V ∩ κ ⁻¹' Bsᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.2, by show κ x.1.1 ∈ ball b ε'; rw [mem_ball, dist_eq_norm]; exact hx⟩, hpsub x.1.2⟩
    · rintro ⟨⟨hyW, hyb'⟩, hyB⟩
      have hyb : κ y ≠ b := fun h => hyB (h ▸ he)
      have hn : ‖κ y - b‖ < ε' := by rwa [mem_preimage, mem_ball, dist_eq_norm] at hyb'
      have hyp : κ y ∈ punct b ε := ⟨norm_pos_iff.2 (sub_ne_zero.2 hyb), lt_of_lt_of_le hn (min_le_left _ _)⟩
      exact ⟨⟨⟨y, hyp⟩, hyW⟩, hn, rfl⟩
  rw [← himgV]
  exact hmain.image _ hι.continuous.continuousOn

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
