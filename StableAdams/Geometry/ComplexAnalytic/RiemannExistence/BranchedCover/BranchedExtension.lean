module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.DiscFillingUnique
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Covering.Proper
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The global branched extension of a finite covering over a branch set

Let `Y` be a Hausdorff space and `B ⊆ Y` a closed set of branch points. Each `b ∈ B` carries a disc
chart `φ b : D → Y`, an open embedding with `φ b 0 = b`; the charts have pairwise disjoint images,
and each chart meets `B` only at its centre (`DiscCharts`). Let `f : E → Y ∖ B` be a covering map
with finite fibres; no surjectivity or connectedness is assumed.

* Over each punctured chart `φ b (D*)`, `f` is classified by `exists_homeomorph_sigma_powD`: a finite
  `K b`, degrees `m b k > 0` and `Φ b : (Σ k, D*) ≃ₜ f⁻¹ (φ b (D*))` over the power maps.
* `GX = E ⊕ Σ b, K b` (one centre point per local monodromy orbit) carries the final topology of
  `ι = Sum.inl : E → GX` and the gluing maps `ψ b : Σ k, D → GX`, which send `(k, 0)` to the centre
  `(b, k)` and `(k, z)` to `ι (Φ b (k, z))` for `z ≠ 0`.
* `qG : GX → Y`, with `qG (ι e) = f e` and `qG (ψ b p) = φ b (p.2 ^ m b p.1)`.

Main results: `GX` is Hausdorff when `Y` is (`t2Space_GX`); `qG` has finite fibres
(`finite_qG_fibre`) and is proper when `B` is closed (`isProperMap_qG`); `ι` is an open embedding
(`isOpenEmbedding_ιG`) with dense image (`dense_range_ιG`) equal to `qG⁻¹ (Y ∖ B)` (`range_ιG`);
and each `ψ b` is an open embedding (`isOpenEmbedding_ψ`).
-/

noncomputable section

open Topology Set

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Disc charts around a set of branch points.** -/
structure DiscCharts {Y : Type} [TopologicalSpace Y] (B : Set Y) where
  /-- the chart at `b` -/
  φ : B → Dd → Y
  emb : ∀ b, IsOpenEmbedding (φ b)
  cen : ∀ b, φ b cenD = b
  disj : ∀ b b', b ≠ b' → Disjoint (range (φ b)) (range (φ b'))
  punc : ∀ b z, φ b z ∈ B → z = cenD

lemma inclDp_ne_cenD (z : Dp) : inclDp z ≠ cenD := fun h =>
  (norm_pos_iff.1 z.2.1) (congrArg Subtype.val h)

lemma isOpenEmbedding_inclDp : IsOpenEmbedding inclDp := by
  refine ⟨isEmbedding_inclDp, ?_⟩
  have : range inclDp = {w : Dd | w.1 ≠ 0} := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact norm_pos_iff.1 z.2.1
    · intro h
      exact ⟨⟨w.1, norm_pos_iff.2 h, w.2⟩, rfl⟩
  rw [this]
  exact isOpen_ne.preimage continuous_subtype_val

section glob

variable {Y : Type} [TopologicalSpace Y] {B : Set Y} (C : DiscCharts B)

/-- The punctured chart `D* → Y ∖ B`. -/
def pc (b : B) : Dp → (Bᶜ : Set Y) :=
  Set.codRestrict (C.φ b ∘ inclDp) Bᶜ fun z h => inclDp_ne_cenD z (C.punc b _ h)

lemma isEmbedding_pc (b : B) : IsEmbedding (pc C b) :=
  ((C.emb b).comp isOpenEmbedding_inclDp).isEmbedding.codRestrict _ _

lemma range_pc (b : B) : range (pc C b) = Subtype.val ⁻¹' range (C.φ b ∘ inclDp) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

lemma isOpen_range_pc (b : B) : IsOpen (range (pc C b)) := by
  rw [range_pc]
  exact ((C.emb b).comp isOpenEmbedding_inclDp).isOpen_range.preimage continuous_subtype_val

/-- `D* ≃ₜ` the punctured chart image. -/
def pcHomeo (b : B) : Dp ≃ₜ range (pc C b) := (isEmbedding_pc C b).toHomeomorph

variable {E : Type} [TopologicalSpace E] {f : E → (Bᶜ : Set Y)} (hf : IsCoveringMap f)
  (hfin : ∀ y, (f ⁻¹' {y}).Finite)

/-- The restriction of `f` over a punctured chart, in the coordinate of `D*`. -/
def fb (b : B) (e : f ⁻¹' range (pc C b)) : Dp :=
  (pcHomeo C b).symm ((range (pc C b)).restrictPreimage f e)

include hf in
lemma isCoveringMap_fb (b : B) : IsCoveringMap (fb C b (f := f)) :=
  ((hf.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage).homeomorph_comp
    (pcHomeo C b).symm

omit [TopologicalSpace E] in
include hfin in
lemma finite_fb (b : B) (z : Dp) : (fb C b (f := f) ⁻¹' {z}).Finite := by
  have : fb C b (f := f) ⁻¹' {z} ⊆ Subtype.val ⁻¹' (f ⁻¹' {pc C b z}) := by
    intro e he
    simp only [mem_preimage, mem_singleton_iff] at he ⊢
    have := congrArg Subtype.val (congrArg (pcHomeo C b) he)
    change ((pcHomeo C b) ((pcHomeo C b).symm _)).1 = _ at this
    rw [Homeomorph.apply_symm_apply] at this
    exact this
  exact ((hfin _).preimage Subtype.val_injective.injOn).subset this

include hf hfin in
theorem locData (b : B) : ∃ (K : Type) (_ : Finite K) (m : K → ℕ) (hm : ∀ k, 0 < m k),
    ∃ Φ : (Σ _ : K, Dp) ≃ₜ (f ⁻¹' range (pc C b) : Set E), ∀ k z, fb C b (Φ ⟨k, z⟩) = powD (hm k) z :=
  exists_homeomorph_sigma_powD (isCoveringMap_fb C hf b) (finite_fb C hfin b)

/-- The local monodromy orbits at `b`. -/
def Kb (b : B) : Type := (locData C hf hfin b).choose

instance (b : B) : Finite (Kb C hf hfin b) := (locData C hf hfin b).choose_spec.choose

/-- The local degrees at `b`. -/
def mb (b : B) : Kb C hf hfin b → ℕ := (locData C hf hfin b).choose_spec.choose_spec.choose

lemma mb_pos (b : B) (k : Kb C hf hfin b) : 0 < mb C hf hfin b k :=
  (locData C hf hfin b).choose_spec.choose_spec.choose_spec.choose k

/-- The local classification at `b`. -/
def Φb (b : B) : (Σ _ : Kb C hf hfin b, Dp) ≃ₜ (f ⁻¹' range (pc C b) : Set E) :=
  (locData C hf hfin b).choose_spec.choose_spec.choose_spec.choose_spec.choose

lemma fb_Φb (b : B) (k : Kb C hf hfin b) (z : Dp) :
    fb C b (Φb C hf hfin b ⟨k, z⟩) = powD (mb_pos C hf hfin b k) z :=
  (locData C hf hfin b).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec k z

lemma f_Φb (b : B) (k : Kb C hf hfin b) (z : Dp) :
    f (Φb C hf hfin b ⟨k, z⟩).1 = pc C b (powD (mb_pos C hf hfin b k) z) := by
  have h := congrArg (pcHomeo C b) (fb_Φb C hf hfin b k z)
  change (pcHomeo C b) ((pcHomeo C b).symm _) = _ at h
  rw [Homeomorph.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- **The glued space**: `E` together with one centre point per local monodromy orbit. -/
def GX : Type := E ⊕ Σ b : B, Kb C hf hfin b

/-- The open part. -/
def ιG : E → GX C hf hfin := Sum.inl

/-- The centre points. -/
def cenG (b : B) (k : Kb C hf hfin b) : GX C hf hfin := Sum.inr ⟨b, k⟩

/-- The punctured point of `D*` underlying a nonzero point of `D`. -/
def toDp (z : Dd) (h : z.1 ≠ 0) : Dp := ⟨z.1, norm_pos_iff.2 h, z.2⟩

open Classical in
/-- **The gluing map** of the filled model at `b`. -/
def ψ (b : B) (p : Σ _ : Kb C hf hfin b, Dd) : GX C hf hfin :=
  if h : p.2.1 = 0 then cenG C hf hfin b p.1 else ιG C hf hfin (Φb C hf hfin b ⟨p.1, toDp p.2 h⟩).1

lemma ψ_of_ne (b : B) (p : Σ _ : Kb C hf hfin b, Dd) (h : p.2.1 ≠ 0) :
    ψ C hf hfin b p = ιG C hf hfin (Φb C hf hfin b ⟨p.1, toDp p.2 h⟩).1 := by
  unfold ψ
  exact dite_eq_right_of_eq_false (eq_false h)

lemma ψ_of_eq (b : B) (p : Σ _ : Kb C hf hfin b, Dd) (h : p.2.1 = 0) :
    ψ C hf hfin b p = cenG C hf hfin b p.1 := by
  unfold ψ
  exact dite_eq_left_of_eq_true (eq_true h)

instance topGX : TopologicalSpace (GX C hf hfin) :=
  TopologicalSpace.coinduced (ιG C hf hfin) inferInstance ⊔
    ⨆ b, TopologicalSpace.coinduced (ψ C hf hfin b) inferInstance

lemma isOpen_GX_iff (s : Set (GX C hf hfin)) :
    IsOpen s ↔ IsOpen (ιG C hf hfin ⁻¹' s) ∧ ∀ b, IsOpen (ψ C hf hfin b ⁻¹' s) := by
  exact isOpen_sup.trans (and_congr Iff.rfl isOpen_iSup_iff)

lemma continuous_ιG : Continuous (ιG C hf hfin) :=
  continuous_iff_coinduced_le.2 le_sup_left

lemma continuous_ψ (b : B) : Continuous (ψ C hf hfin b) :=
  continuous_iff_coinduced_le.2 ((le_iSup (fun b => TopologicalSpace.coinduced (ψ C hf hfin b)
    inferInstance) b).trans le_sup_right)

/-- **The projection** of the glued space. -/
def qG : GX C hf hfin → Y
  | Sum.inl e => (f e).1
  | Sum.inr p => p.1.1

lemma qG_ιG (e : E) : qG C hf hfin (ιG C hf hfin e) = (f e).1 := rfl

lemma qG_ψ (b : B) (p : Σ _ : Kb C hf hfin b, Dd) :
    qG C hf hfin (ψ C hf hfin b p) = C.φ b (fillMap (mb C hf hfin b) (mb_pos C hf hfin b) p) := by
  by_cases h : p.2.1 = 0
  · rw [ψ_of_eq C hf hfin b p h]
    have hz : fillMap (mb C hf hfin b) (mb_pos C hf hfin b) p = cenD := by
      apply Subtype.ext
      rw [fillMap_val, h, zero_pow (mb_pos C hf hfin b p.1).ne']
      rfl
    rw [hz, C.cen]
    rfl
  · rw [ψ_of_ne C hf hfin b p h, qG_ιG, f_Φb C hf hfin]
    rfl

lemma continuous_qG : Continuous (qG C hf hfin) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_GX_iff]
  refine ⟨hU.preimage (continuous_subtype_val.comp hf.continuous), fun b => ?_⟩
  have : ψ C hf hfin b ⁻¹' (qG C hf hfin ⁻¹' U) =
      (C.φ b ∘ fillMap (mb C hf hfin b) (mb_pos C hf hfin b)) ⁻¹' U := by
    ext p
    simp only [mem_preimage, Function.comp_apply, qG_ψ]
  rw [this]
  exact hU.preimage ((C.emb b).continuous.comp (continuous_fillMap _ _))

lemma ψ_puncIncl (b : B) (q : Σ _ : Kb C hf hfin b, Dp) :
    ψ C hf hfin b (puncIncl q) = ιG C hf hfin (Φb C hf hfin b q).1 :=
  ψ_of_ne C hf hfin b (puncIncl q) (norm_pos_iff.1 q.2.2.1)

lemma ιG_injective : Function.Injective (ιG C hf hfin) := Sum.inl_injective

lemma isOpenMap_ιG : IsOpenMap (ιG C hf hfin) := by
  intro U hU
  rw [isOpen_GX_iff]
  refine ⟨by rw [preimage_image_eq _ (ιG_injective C hf hfin)]; exact hU, fun b => ?_⟩
  have : ψ C hf hfin b ⁻¹' (ιG C hf hfin '' U) =
      puncIncl '' ((fun q => (Φb C hf hfin b q).1) ⁻¹' U) := by
    ext ⟨k, z⟩
    constructor
    · rintro ⟨e, he, hpe⟩
      by_cases h : z.1 = 0
      · rw [ψ_of_eq C hf hfin b ⟨k, z⟩ h] at hpe
        exact (Sum.inl_ne_inr hpe).elim
      · refine ⟨⟨k, toDp z h⟩, ?_, rfl⟩
        rw [ψ_of_ne C hf hfin b ⟨k, z⟩ h] at hpe
        rw [mem_preimage, ← ιG_injective C hf hfin hpe]
        exact he
    · rintro ⟨q, hq, hqe⟩
      rw [← hqe]
      exact ⟨_, hq, (ψ_puncIncl C hf hfin b q).symm⟩
  rw [this]
  exact isOpenEmbedding_puncIncl.isOpenMap _
    (hU.preimage (continuous_subtype_val.comp (Φb C hf hfin b).continuous))

lemma isOpenEmbedding_ιG : IsOpenEmbedding (ιG C hf hfin) :=
  .of_continuous_injective_isOpenMap (continuous_ιG C hf hfin) (ιG_injective C hf hfin)
    (isOpenMap_ιG C hf hfin)

lemma ψ_injective (b : B) : Function.Injective (ψ C hf hfin b) := by
  rintro ⟨k, z⟩ ⟨k', z'⟩ hpp
  by_cases h : z.1 = 0 <;> by_cases h' : z'.1 = 0
  · rw [ψ_of_eq C hf hfin b ⟨k, z⟩ h, ψ_of_eq C hf hfin b ⟨k', z'⟩ h'] at hpp
    have hk := (Sigma.mk.inj_iff.1 (Sum.inr_injective hpp)).2
    have hk' : k = k' := eq_of_heq hk
    subst hk'
    have : z = z' := Subtype.ext (h.trans h'.symm)
    rw [this]
  · rw [ψ_of_eq C hf hfin b ⟨k, z⟩ h, ψ_of_ne C hf hfin b ⟨k', z'⟩ h'] at hpp
    exact (Sum.inl_ne_inr hpp.symm).elim
  · rw [ψ_of_ne C hf hfin b ⟨k, z⟩ h, ψ_of_eq C hf hfin b ⟨k', z'⟩ h'] at hpp
    exact (Sum.inl_ne_inr hpp).elim
  · rw [ψ_of_ne C hf hfin b ⟨k, z⟩ h, ψ_of_ne C hf hfin b ⟨k', z'⟩ h'] at hpp
    have := (Φb C hf hfin b).injective (Subtype.ext (ιG_injective C hf hfin hpp))
    exact congrArg puncIncl this

lemma qG_ψ_mem (b : B) (p : Σ _ : Kb C hf hfin b, Dd) : qG C hf hfin (ψ C hf hfin b p) ∈ range (C.φ b) :=
  ⟨_, (qG_ψ C hf hfin b p).symm⟩

lemma qG_cenG (b : B) (k : Kb C hf hfin b) : qG C hf hfin (cenG C hf hfin b k) = b := rfl

lemma eq_of_mem_range (b b' : B) (h : (b' : Y) ∈ range (C.φ b)) : b' = b := by
  by_contra hne
  exact (C.disj b' b hne).ne_of_mem ⟨cenD, C.cen b'⟩ h rfl

lemma mem_range_ψ (b : B) (x : GX C hf hfin) (hx : qG C hf hfin x ∈ range (C.φ b)) :
    x ∈ range (ψ C hf hfin b) := by
  rcases x with e | ⟨b', k⟩
  · obtain ⟨w, hw⟩ := hx
    have hwB : (f e).1 ∉ B := (f e).2
    have hw0 : w.1 ≠ 0 := by
      intro h0
      have : w = cenD := Subtype.ext h0
      rw [this, C.cen] at hw
      exact hwB (by rw [show (f e).1 = (b : Y) from hw.symm]; exact b.2)
    let z := toDp w hw0
    have hz : f e = pc C b z := Subtype.ext hw.symm
    let x' : (f ⁻¹' range (pc C b) : Set E) := ⟨e, ⟨z, hz.symm⟩⟩
    refine ⟨puncIncl ((Φb C hf hfin b).symm x'), ?_⟩
    rw [ψ_puncIncl, Homeomorph.apply_symm_apply]
    rfl
  · have := eq_of_mem_range C b b' hx
    subst this
    exact ⟨⟨k, cenD⟩, ψ_of_eq C hf hfin b' ⟨k, cenD⟩ rfl⟩

lemma range_ψ (b : B) : range (ψ C hf hfin b) = qG C hf hfin ⁻¹' range (C.φ b) := by
  ext x
  exact ⟨fun ⟨p, hp⟩ => hp ▸ qG_ψ_mem C hf hfin b p, mem_range_ψ C hf hfin b x⟩

lemma isOpenMap_ψ (b : B) : IsOpenMap (ψ C hf hfin b) := by
  intro V hV
  rw [isOpen_GX_iff]
  constructor
  · have hO : IsOpen (f ⁻¹' range (pc C b)) := (isOpen_range_pc C b).preimage hf.continuous
    have : ιG C hf hfin ⁻¹' (ψ C hf hfin b '' V) =
        Subtype.val '' ((fun x => puncIncl ((Φb C hf hfin b).symm x)) ⁻¹' V) := by
      ext e
      constructor
      · rintro ⟨⟨k, z⟩, hp, hpe⟩
        by_cases h : z.1 = 0
        · rw [ψ_of_eq C hf hfin b ⟨k, z⟩ h] at hpe
          exact (Sum.inl_ne_inr hpe.symm).elim
        · rw [ψ_of_ne C hf hfin b ⟨k, z⟩ h] at hpe
          have he := ιG_injective C hf hfin hpe
          refine ⟨Φb C hf hfin b ⟨k, toDp z h⟩, ?_, he⟩
          rw [mem_preimage, Homeomorph.symm_apply_apply]
          exact hp
      · rintro ⟨x', hx', rfl⟩
        refine ⟨_, hx', ?_⟩
        rw [ψ_puncIncl, Homeomorph.apply_symm_apply]
    rw [this]
    exact hO.isOpenMap_subtype_val _
      (hV.preimage (isOpenEmbedding_puncIncl.continuous.comp (Φb C hf hfin b).symm.continuous))
  · intro b'
    by_cases hb : b' = b
    · subst hb
      rw [preimage_image_eq _ (ψ_injective C hf hfin b')]
      exact hV
    · have : ψ C hf hfin b' ⁻¹' (ψ C hf hfin b '' V) = ∅ := by
        ext p'
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p _ hpp
        exact (C.disj b' b hb).ne_of_mem (qG_ψ_mem C hf hfin b' p')
          (hpp ▸ qG_ψ_mem C hf hfin b p) rfl
      rw [this]
      exact isOpen_empty

lemma isOpenEmbedding_ψ (b : B) : IsOpenEmbedding (ψ C hf hfin b) :=
  .of_continuous_injective_isOpenMap (continuous_ψ C hf hfin b) (ψ_injective C hf hfin b)
    (isOpenMap_ψ C hf hfin b)

lemma range_ιG : range (ιG C hf hfin) = qG C hf hfin ⁻¹' Bᶜ := by
  ext x
  rcases x with e | ⟨b, k⟩
  · exact ⟨fun _ => (f e).2, fun _ => ⟨e, rfl⟩⟩
  · constructor
    · rintro ⟨e, he⟩
      exact (Sum.inl_ne_inr he).elim
    · intro h
      exact (h b.2).elim

lemma dense_range_ιG : Dense (range (ιG C hf hfin)) := by
  intro x
  rcases x with e | ⟨b, k⟩
  · exact subset_closure ⟨e, rfl⟩
  · have hc : (⟨k, cenD⟩ : Σ _ : Kb C hf hfin b, Dd) ∈ closure puncSet := by
      rw [dense_puncSet.closure_eq]; trivial
    have := map_mem_closure (continuous_ψ C hf hfin b) hc (t := range (ιG C hf hfin))
      (fun p hp => ⟨_, (ψ_of_ne C hf hfin b p hp).symm⟩)
    rwa [ψ_of_eq C hf hfin b ⟨k, cenD⟩ rfl] at this

lemma qG_fibre_cen (b : B) : qG C hf hfin ⁻¹' {(b : Y)} = range (cenG C hf hfin b) := by
  ext x
  rcases x with e | ⟨b', k⟩
  · change (f e).1 = (b : Y) ↔ ∃ k, cenG C hf hfin b k = ιG C hf hfin e
    constructor
    · intro h
      exact ((f e).2 (by rw [h]; exact b.2)).elim
    · rintro ⟨k, hk⟩
      exact (Sum.inl_ne_inr hk.symm).elim
  · change (b' : Y) = (b : Y) ↔ ∃ k', cenG C hf hfin b k' = cenG C hf hfin b' k
    constructor
    · intro h
      have : b' = b := Subtype.ext h
      subst this
      exact ⟨k, rfl⟩
    · rintro ⟨k', hk'⟩
      have := (Sigma.mk.inj_iff.1 (Sum.inr_injective hk')).1
      rw [this]

lemma finite_qG_fibre (y : Y) : (qG C hf hfin ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ B
  · have := qG_fibre_cen C hf hfin ⟨y, hy⟩
    simp only at this
    rw [this]
    exact finite_range _
  · have : qG C hf hfin ⁻¹' {y} ⊆ ιG C hf hfin '' (f ⁻¹' {⟨y, hy⟩}) := by
      intro x hx
      rcases x with e | ⟨b, k⟩
      · exact ⟨e, Subtype.ext hx, rfl⟩
      · exact (hy (hx ▸ b.2)).elim
    exact ((hfin _).image _).subset this

instance t2Space_GX [T2Space Y] : T2Space (GX C hf hfin) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hq : qG C hf hfin x = qG C hf hfin y
  · by_cases hb : ∃ b, qG C hf hfin x ∈ range (C.φ b)
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨p, rfl⟩ := mem_range_ψ C hf hfin b x hb
      obtain ⟨p', rfl⟩ := mem_range_ψ C hf hfin b y (hq ▸ hb)
      have hne : p ≠ p' := fun h => hxy (h ▸ rfl)
      obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := t2_separation hne
      exact ⟨_, _, isOpenMap_ψ C hf hfin b u hu, isOpenMap_ψ C hf hfin b v hv, mem_image_of_mem _ hpu,
        mem_image_of_mem _ hpv, (disjoint_image_iff (ψ_injective C hf hfin b)).2 huv⟩
    · push Not at hb
      rcases x with e | ⟨b, k⟩
      · rcases y with e' | ⟨b', k'⟩
        · have hff : f e = f e' := Subtype.ext hq
          have hne : e ≠ e' := fun h => hxy (h ▸ rfl)
          obtain ⟨s₁, s₂, h₁, h₂, he₁, he₂, hs⟩ := hf.isSeparatedMap e e' hff hne
          exact ⟨_, _, isOpenMap_ιG C hf hfin _ h₁, isOpenMap_ιG C hf hfin _ h₂,
            mem_image_of_mem _ he₁, mem_image_of_mem _ he₂,
            (disjoint_image_iff (ιG_injective C hf hfin)).2 hs⟩
        · exact (hb b' (hq ▸ ⟨cenD, C.cen b'⟩)).elim
      · exact (hb b ⟨cenD, C.cen b⟩).elim
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hq
    exact ⟨_, _, hu.preimage (continuous_qG C hf hfin), hv.preimage (continuous_qG C hf hfin),
      hxu, hyv, huv.preimage _⟩

lemma isClosedMap_qG (hB : IsClosed B) : IsClosedMap (qG C hf hfin) := by
  let v : Option B → Set Y := fun o => o.elim Bᶜ fun b => range (C.φ b)
  have hv : ∀ o, IsOpen (v o) := fun o => by
    cases o with
    | none => exact hB.isOpen_compl
    | some b => exact (C.emb b).isOpen_range
  have hcov : TopologicalSpace.IsOpenCover fun o => (⟨v o, hv o⟩ : TopologicalSpace.Opens Y) :=
    TopologicalSpace.IsOpenCover.of_sets hv (Set.eq_univ_of_forall fun y => by
      by_cases hy : y ∈ B
      · exact Set.mem_iUnion.2 ⟨some ⟨y, hy⟩, ⟨cenD, C.cen ⟨y, hy⟩⟩⟩
      · exact Set.mem_iUnion.2 ⟨none, hy⟩)
  rw [hcov.isClosedMap_iff_restrictPreimage]
  intro o
  cases o with
  | none =>
    let h : E ≃ₜ (qG C hf hfin ⁻¹' Bᶜ : Set (GX C hf hfin)) :=
      (isOpenEmbedding_ιG C hf hfin).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_ιG C hf hfin))
    have heq : (Bᶜ : Set Y).restrictPreimage (qG C hf hfin) = f ∘ h.symm := by
      funext x
      obtain ⟨e, rfl⟩ := h.surjective x
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      rfl
    change IsClosedMap ((Bᶜ : Set Y).restrictPreimage (qG C hf hfin))
    rw [heq]
    exact (hf.isClosedMap_of_finite hfin).comp h.symm.isClosedMap
  | some b =>
    let h : (Σ _ : Kb C hf hfin b, Dd) ≃ₜ (qG C hf hfin ⁻¹' range (C.φ b) : Set (GX C hf hfin)) :=
      (isOpenEmbedding_ψ C hf hfin b).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_ψ C hf hfin b))
    let g : Dd ≃ₜ range (C.φ b) := (C.emb b).isEmbedding.toHomeomorph
    have heq : (range (C.φ b)).restrictPreimage (qG C hf hfin) =
        g ∘ fillMap (mb C hf hfin b) (mb_pos C hf hfin b) ∘ h.symm := by
      funext x
      obtain ⟨p, rfl⟩ := h.surjective x
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
      exact Subtype.ext (qG_ψ C hf hfin b p)
    change IsClosedMap ((range (C.φ b)).restrictPreimage (qG C hf hfin))
    rw [heq]
    exact g.isClosedMap.comp ((isProperMap_fillMap _ _).isClosedMap.comp h.symm.isClosedMap)

lemma isProperMap_qG (hB : IsClosed B) : IsProperMap (qG C hf hfin) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_qG C hf hfin,
    isClosedMap_qG C hf hfin hB, fun y => (finite_qG_fibre C hf hfin y).isCompact⟩

end glob

end Artin

end StableAdams.EtaleHomotopyType
