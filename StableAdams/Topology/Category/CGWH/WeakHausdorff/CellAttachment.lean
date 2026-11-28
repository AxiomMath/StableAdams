module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.CGWH
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak Hausdorff spaces: equalizer tests and cell attachments

* `EqClosed X`: for every compact Hausdorff `M` and maps `a b : M → X`, the equalizer
  `{m | a m = b m}` is closed. Weak Hausdorff spaces satisfy it (`IsWeakHausdorff.eqClosed`),
  and a compactly generated space satisfying it is weak Hausdorff (`isWeakHausdorff_of_eqClosed`).
* `AttachData`: the set-level description of a pushout `P = X ∪_A B` of a weak Hausdorff space
  `X` along a closed subset `A` of a Hausdorff space `B` which is a disjoint union of compact
  clopen pieces (the fibres of `κ`). Under these hypotheses `P` satisfies `EqClosed`
  (`AttachData.eqClosed`), hence is weak Hausdorff when it is compactly generated.
-/

open Topology Set

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TopModel

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

/-- Equalizers of pairs of maps out of compact Hausdorff spaces are closed. -/
def EqClosed (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (M : CompHaus.{u}) (a b : C(M, X)), IsClosed {m | a m = b m}

section Basic

variable {X : Type u} [TopologicalSpace X]

lemma IsWeakHausdorff.eqClosed (hX : IsWeakHausdorff X) : EqClosed X := by
  intro M a b
  let K : CompHaus.{u} := CompHaus.of (M ⊕ M)
  let g : C(K, X) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  have := hX.t2Space_range g
  let a' : M → Set.range g := fun m => ⟨a m, Sum.inl m, rfl⟩
  let b' : M → Set.range g := fun m => ⟨b m, Sum.inr m, rfl⟩
  have ha' : Continuous a' := a.continuous.subtype_mk _
  have hb' : Continuous b' := b.continuous.subtype_mk _
  have : {m | a m = b m} = {m | a' m = b' m} := by
    ext m; simp [a', b', Subtype.ext_iff]
  rw [this]
  exact isClosed_eq ha' hb'

lemma isWeakHausdorff_of_eqClosed [UCompactlyGeneratedSpace.{u} X] (h : EqClosed X) :
    IsWeakHausdorff X := by
  intro K g
  refine UCompactlyGeneratedSpace.isClosed fun L h' => ?_
  let LK : CompHaus.{u} := CompHaus.of (L × K)
  have hE := h LK ⟨fun p : L × K => h' p.1, h'.continuous.comp continuous_fst⟩
    ⟨fun p : L × K => g p.2, g.continuous.comp continuous_snd⟩
  have : h' ⁻¹' Set.range g = Prod.fst '' {p : L × K | h' p.1 = g p.2} := by
    ext l
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(l, k), hk.symm, rfl⟩
    · rintro ⟨⟨l', k⟩, hk, rfl⟩; exact ⟨k, hk.symm⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hE

/-- Compact subsets of a Hausdorff space have closed images in a weak Hausdorff space. -/
lemma IsWeakHausdorff.isClosed_image (hX : IsWeakHausdorff X) {S : Type u} [TopologicalSpace S]
    [T2Space S] {K : Set S} (hK : IsCompact K) (f : C(S, X)) : IsClosed (f '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h := hX (CompHaus.of K) ⟨fun k => f k.1, f.continuous.comp continuous_subtype_val⟩
  have e : Set.range (fun k : K => f k.1) = f '' K := by ext; simp
  rw [← e]
  exact h

end Basic

/-! ### Sums -/

/-- **Sums of weak Hausdorff spaces are weak Hausdorff.** -/
lemma isWeakHausdorff_sigma {ι : Type u} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, IsWeakHausdorff (Z i)) : IsWeakHausdorff (Σ i, Z i) := by
  intro K f
  refine isClosed_sigma_iff.2 fun i => ?_
  let Ki : Set K := f ⁻¹' Set.range (Sigma.mk i)
  have hKi : IsClosed Ki := (isClosed_range_sigmaMk).preimage f.continuous
  have : CompactSpace Ki := isCompact_iff_compactSpace.1 hKi.isCompact
  have hmem : ∀ k : Ki, (f k.1).1 = i := by
    rintro ⟨k, z, hz⟩; rw [← hz]
  let g : Ki → Z i := fun k => cast (congrArg Z (hmem k)) (f k.1).2
  have hfg : ∀ k : Ki, f k.1 = ⟨i, g k⟩ := by
    intro k
    apply Sigma.ext (hmem k)
    simp [g]
  have hg : Continuous g := by
    have hemb : IsEmbedding (Sigma.mk i : Z i → Σ i, Z i) := IsEmbedding.sigmaMk
    rw [hemb.continuous_iff]
    have : (Sigma.mk i ∘ g) = fun k : Ki => f k.1 := funext fun k => (hfg k).symm
    rw [this]
    exact f.continuous.comp continuous_subtype_val
  have h := hZ i (CompHaus.of Ki) ⟨g, hg⟩
  convert h using 1
  ext z
  constructor
  · rintro ⟨k, hk⟩
    have hk' : k ∈ Ki := ⟨z, hk.symm⟩
    refine ⟨⟨k, hk'⟩, ?_⟩
    have := hfg ⟨k, hk'⟩
    rw [hk] at this
    exact (sigma_mk_injective this).symm
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, hfg k⟩

/-! ### Attaching cells -/

section Attach

variable {X B P : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace P]
  {ι : Type*} {A : Set B}

/-- The set-level description of a pushout `P = X ∪_A B` where `A ⊆ B` is closed and `B` is
Hausdorff, decomposed by `κ` into compact clopen pieces. -/
structure AttachData (f : C(A, X)) (qX : C(X, P)) (qB : C(B, P)) (κ : B → ι) : Prop where
  hX : IsWeakHausdorff X
  t2 : T2Space B
  closedA : IsClosed A
  clopen : ∀ i, IsClopen (κ ⁻¹' {i})
  compact : ∀ i, IsCompact (κ ⁻¹' {i})
  comm : ∀ a : A, qB a = qX (f a)
  surj : ∀ p, (∃ x, qX x = p) ∨ ∃ b, qB b = p
  closed : ∀ F : Set P, IsClosed (qX ⁻¹' F) → IsClosed (qB ⁻¹' F) → IsClosed F
  injX : Function.Injective qX
  XB : ∀ x b, qX x = qB b → ∃ a : A, (a : B) = b ∧ f a = x
  BB : ∀ b b', qB b = qB b' → b ∉ A → b = b'

namespace AttachData

variable {f : C(A, X)} {qX : C(X, P)} {qB : C(B, P)} {κ : B → ι}
  (h : AttachData f qX qB κ)
include h

lemma isOpen (F : Set P) (h1 : IsOpen (qX ⁻¹' F)) (h2 : IsOpen (qB ⁻¹' F)) : IsOpen F := by
  rw [← isClosed_compl_iff]
  exact h.closed _ (by rw [preimage_compl]; exact h1.isClosed_compl)
    (by rw [preimage_compl]; exact h2.isClosed_compl)

lemma mem_A_of_eq {x : X} {b : B} (he : qX x = qB b) : b ∈ A := by
  obtain ⟨a, rfl, -⟩ := h.XB x b he
  exact a.2

lemma preimage_qX_image_qB {S : Set B} (hS : Disjoint S A) : qX ⁻¹' (qB '' S) = ∅ := by
  ext x
  simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro s hs he
  exact Set.disjoint_left.1 hS hs (h.mem_A_of_eq he.symm)

lemma preimage_qB_image_qB {S : Set B} (hS : Disjoint S A) : qB ⁻¹' (qB '' S) = S := by
  ext b
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨s, hs, he⟩
    rw [← h.BB s b he (Set.disjoint_left.1 hS hs)]
    exact hs
  · intro hb; exact ⟨b, hb, rfl⟩

lemma isOpen_image_qB {S : Set B} (hS : IsOpen S) (hSA : Disjoint S A) : IsOpen (qB '' S) :=
  h.isOpen _ (by rw [h.preimage_qX_image_qB hSA]; exact isOpen_empty)
    (by rw [h.preimage_qB_image_qB hSA]; exact hS)

lemma isClosed_image_qB {S : Set B} (hS : IsClosed S) (hSA : Disjoint S A) :
    IsClosed (qB '' S) :=
  h.closed _ (by rw [h.preimage_qX_image_qB hSA]; exact isClosed_empty)
    (by rw [h.preimage_qB_image_qB hSA]; exact hS)

lemma preimage_qB_range_qX : qB ⁻¹' Set.range qX = A := by
  ext b
  constructor
  · rintro ⟨x, hx⟩; exact h.mem_A_of_eq hx
  · intro hb; exact ⟨f ⟨b, hb⟩, (h.comm ⟨b, hb⟩).symm⟩

lemma isClosed_range_qX : IsClosed (Set.range qX) :=
  h.closed _ (by rw [preimage_range]; exact isClosed_univ)
    (by rw [h.preimage_qB_range_qX]; exact h.closedA)

lemma isClosedEmbedding_qX : IsClosedEmbedding qX := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap qX.continuous h.injX ?_
  intro C hC
  refine h.closed _ ?_ ?_
  · rw [h.injX.preimage_image]; exact hC
  · have : qB ⁻¹' (qX '' C) = Subtype.val '' (f ⁻¹' C) := by
      ext b
      constructor
      · rintro ⟨x, hx, he⟩
        obtain ⟨a, rfl, hfa⟩ := h.XB x b he
        exact ⟨a, by simp only [mem_preimage, hfa]; exact hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨f a, ha, (h.comm a).symm⟩
    rw [this]
    exact h.closedA.isClosedMap_subtype_val _ (hC.preimage f.continuous)

/-- A subset of `B` meeting each piece in a closed set is closed. -/
lemma isClosed_of_pieces {N : Set B} (hN : ∀ i, IsClosed (N ∩ κ ⁻¹' {i})) : IsClosed N := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro b hb
  refine ⟨κ ⁻¹' {κ b} ∩ (N ∩ κ ⁻¹' {κ b})ᶜ, ?_, ((h.clopen _).isOpen.inter
    (hN _).isOpen_compl), ⟨rfl, fun h' => hb h'.1⟩⟩
  rintro c ⟨hc1, hc2⟩ hcN
  exact hc2 ⟨hcN, hc1⟩

/-- Only finitely many pieces meet the image of a compact set outside `A`. -/
lemma finite_pieces {K : Set P} (hK : IsCompact K) :
    {i | ∃ β, κ β = i ∧ β ∉ A ∧ qB β ∈ K}.Finite := by
  classical
  set Fi := {i | ∃ β, κ β = i ∧ β ∉ A ∧ qB β ∈ K}
  rcases isEmpty_or_nonempty B with hB | hB
  · convert Set.finite_empty
    ext i
    simp only [Fi, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    exact fun b => isEmptyElim b
  choose! β hβ using fun i (hi : i ∈ Fi) => hi
  have := h.t2
  -- every subset of the chosen points is closed
  have hcl : ∀ T ⊆ Fi, IsClosed (qB '' (β '' T)) := by
    intro T hT
    refine h.isClosed_image_qB ?_ ?_
    · refine h.isClosed_of_pieces fun i => ?_
      refine Set.Subsingleton.isClosed ?_
      rintro _ ⟨⟨j, hj, rfl⟩, hji⟩ _ ⟨⟨j', hj', rfl⟩, hj'i⟩
      have e1 : κ (β j) = j := (hβ j (hT hj)).1
      have e2 : κ (β j') = j' := (hβ j' (hT hj')).1
      have hji' : κ (β j) = i := hji
      have hj'i' : κ (β j') = i := hj'i
      have : j = j' := by rw [← e1, ← e2, hji', hj'i']
      rw [this]
    · rw [Set.disjoint_left]
      rintro _ ⟨j, hj, rfl⟩
      exact (hβ j (hT hj)).2.1
  let S : Set P := qB '' (β '' Fi)
  have hSK : S ⊆ K := by
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact (hβ j hj).2.2
  have hScpt : IsCompact S := hK.of_isClosed_subset (hcl Fi le_rfl) hSK
  have : DiscreteTopology S := by
    refine discreteTopology_iff_isOpen_singleton.2 fun s => ?_
    rw [← isClosed_compl_iff]
    obtain ⟨_, ⟨j, hj, rfl⟩, hs⟩ := s.2
    have : ({s}ᶜ : Set S) = Subtype.val ⁻¹' (qB '' (β '' (Fi \ {j}))) := by
      ext t
      obtain ⟨_, ⟨k, hk, rfl⟩, ht⟩ := t.2
      simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_image]
      constructor
      · intro hne
        refine ⟨β k, ⟨k, ⟨hk, fun hkj => hne ?_⟩, rfl⟩, ht⟩
        apply Subtype.ext
        rw [← ht, ← hs, show k = j from hkj]
      · rintro ⟨_, ⟨k', ⟨hk', hk'j⟩, rfl⟩, he⟩ hts
        apply hk'j
        have h1 : qB (β k') = qB (β j) := by rw [he, hts, ← hs]
        have h2 := h.BB _ _ h1 (hβ k' hk').2.1
        have e1 := (hβ k' hk').1
        have e2 := (hβ j hj).1
        rw [← e1, ← e2, h2]
        rfl
    rw [this]
    exact (hcl _ sdiff_subset).preimage continuous_subtype_val
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScpt
  have hSfin : S.Finite := Set.finite_coe_iff.1 finite_of_compact_of_discrete
  refine Set.Finite.of_finite_image (f := fun i => qB (β i)) ?_ ?_
  · refine hSfin.subset ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨β j, ⟨j, hj, rfl⟩, rfl⟩
  · intro j hj j' hj' he
    have h2 := h.BB _ _ he (hβ j hj).2.1
    rw [← (hβ j hj).1, ← (hβ j' hj').1, h2]

lemma cases_point (p : P) : (∃ x, qX x = p) ∨ ∃ β, β ∉ A ∧ qB β = p := by
  rcases h.surj p with hx | ⟨β, hβ⟩
  · exact Or.inl hx
  · by_cases hβA : β ∈ A
    · exact Or.inl ⟨f ⟨β, hβA⟩, by rw [← hβ, h.comm ⟨β, hβA⟩]⟩
    · exact Or.inr ⟨β, hβA, hβ⟩

/-- Separation when `a m` lies in an open cell and `b m` in `X`. -/
lemma sep_cell_X {M : Type*} [TopologicalSpace M] (a b : C(M, P)) {m : M} {β : B}
    (hβ : β ∉ A) (ha : a m = qB β) (hb : b m ∈ Set.range qX) :
    ∃ O : Set M, IsOpen O ∧ m ∈ O ∧ ∀ m' ∈ O, a m' ≠ b m' := by
  have := h.t2
  set Bi := κ ⁻¹' {κ β}
  have hBi := h.compact (κ β)
  obtain ⟨U, V, hU, hV, hβU, hAV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := β)) (hBi.inter_right h.closedA)
    (Set.disjoint_singleton_left.2 fun h' => hβ h'.2)
  have hβU' : β ∈ U := hβU rfl
  set N := Bi \ V
  have hN : IsClosed N := (h.clopen _).isClosed.sdiff hV
  have hNA : Disjoint N A := by
    rw [Set.disjoint_left]
    rintro c ⟨hc1, hc2⟩ hcA
    exact hc2 (hAV ⟨hc1, hcA⟩)
  have hUBN : U ∩ Bi ⊆ N := fun c hc => ⟨hc.2, fun hcV => Set.disjoint_left.1 hUV hc.1 hcV⟩
  have hO1 : IsOpen (qB '' (U ∩ Bi)) :=
    h.isOpen_image_qB (hU.inter (h.clopen _).isOpen) (hNA.mono_left hUBN)
  refine ⟨a ⁻¹' (qB '' (U ∩ Bi)) ∩ b ⁻¹' (qB '' N)ᶜ,
    (hO1.preimage a.continuous).inter
      ((h.isClosed_image_qB hN hNA).isOpen_compl.preimage b.continuous), ⟨?_, ?_⟩, ?_⟩
  · exact ⟨β, ⟨hβU', rfl⟩, ha.symm⟩
  · rintro ⟨n, hn, he⟩
    obtain ⟨x, hx⟩ := hb
    exact Set.disjoint_left.1 hNA hn (h.mem_A_of_eq (hx.trans he.symm))
  · rintro m' ⟨⟨u, hu, hau⟩, hbm'⟩ he
    exact hbm' ⟨u, hUBN hu, hau.trans he⟩

/-- Separation when both points lie in open cells. -/
lemma sep_cell_cell {M : Type*} [TopologicalSpace M] (a b : C(M, P)) {m : M} {β β' : B}
    (hβ : β ∉ A) (hβ' : β' ∉ A) (ha : a m = qB β) (hb : b m = qB β') (hne : a m ≠ b m) :
    ∃ O : Set M, IsOpen O ∧ m ∈ O ∧ ∀ m' ∈ O, a m' ≠ b m' := by
  have := h.t2
  have hββ : β ≠ β' := fun e => hne (by rw [ha, hb, e])
  obtain ⟨W, W', hW, hW', hβW, hβW', hWW⟩ := t2_separation hββ
  have dA : ∀ S : Set B, Disjoint (S ∩ Aᶜ) A := fun S =>
    Set.disjoint_left.2 fun _ hc hcA => hc.2 hcA
  refine ⟨a ⁻¹' (qB '' (W ∩ Aᶜ)) ∩ b ⁻¹' (qB '' (W' ∩ Aᶜ)),
    ((h.isOpen_image_qB (hW.inter h.closedA.isOpen_compl) (dA W)).preimage a.continuous).inter
      ((h.isOpen_image_qB (hW'.inter h.closedA.isOpen_compl) (dA W')).preimage b.continuous),
    ⟨⟨β, ⟨hβW, hβ⟩, ha.symm⟩, ⟨β', ⟨hβW', hβ'⟩, hb.symm⟩⟩, ?_⟩
  rintro m' ⟨⟨w, hw, hwa⟩, ⟨w', hw', hwb⟩⟩ he
  have := h.BB w w' (hwa.trans (he.trans hwb.symm)) hw.2
  rw [this] at hw
  exact Set.disjoint_left.1 hWW hw.1 hw'.1

/-- Neighbourhoods of points of `X` whose cell parts lie in a prescribed open set. -/
lemma exists_nhd_X {BF U0 : Set B} (hBFc : IsCompact BF) (hBFcl : IsClosed BF) (hU0 : IsOpen U0)
    (z : X) (hz : Subtype.val '' (f ⁻¹' {z}) ∩ BF ⊆ U0) :
    ∃ Ut : Set P, IsOpen Ut ∧ qX z ∈ Ut ∧
      ∀ p ∈ Ut, p ∉ Set.range qX → ∃ g, (g ∈ U0 ∨ g ∉ BF) ∧ g ∉ A ∧ qB g = p := by
  have := h.t2
  set Kz : Set A := Subtype.val ⁻¹' (BF \ U0)
  have hKz : IsCompact Kz :=
    h.closedA.isClosedEmbedding_subtypeVal.isCompact_preimage (hBFc.diff hU0)
  have hC : IsClosed (f '' Kz) := IsWeakHausdorff.isClosed_image h.hX hKz f
  have hzC : z ∉ f '' Kz := by
    rintro ⟨a, ⟨haBF, haU0⟩, hfa⟩
    exact haU0 (hz ⟨⟨a, hfa, rfl⟩, haBF⟩)
  set U := (f '' Kz)ᶜ
  have hU : IsOpen U := hC.isOpen_compl
  have hfU : ∀ a : A, f a ∈ U → (a : B) ∈ U0 ∨ (a : B) ∉ BF := by
    intro a ha
    by_contra hcon
    rw [not_or, not_not] at hcon
    exact ha ⟨a, ⟨hcon.2, hcon.1⟩, rfl⟩
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (hU.preimage f.continuous)
  set G := W ∩ (U0 ∪ BFᶜ)
  have hG : IsOpen G := hW.inter (hU0.union hBFcl.isOpen_compl)
  set Ut := qX '' U ∪ qB '' (G ∩ Aᶜ)
  have hdA : Disjoint (G ∩ Aᶜ) A := Set.disjoint_left.2 fun _ hc hcA => hc.2 hcA
  have h1 : qX ⁻¹' Ut = U := by
    rw [preimage_union, h.injX.preimage_image, h.preimage_qX_image_qB hdA, union_empty]
  have h2 : qB ⁻¹' Ut = G := by
    rw [preimage_union, h.preimage_qB_image_qB hdA]
    ext g
    simp only [mem_union, mem_preimage, mem_image]
    constructor
    · rintro (⟨x, hx, he⟩ | hg)
      · obtain ⟨a, rfl, hfa⟩ := h.XB x g he
        have haW : (a : B) ∈ W := by
          change a ∈ Subtype.val ⁻¹' W
          rw [hWU]; change f a ∈ U; rw [hfa]; exact hx
        refine ⟨haW, ?_⟩
        rcases hfU a (by rw [hfa]; exact hx) with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
      · exact hg.1
    · intro hg
      by_cases hgA : g ∈ A
      · left
        refine ⟨f ⟨g, hgA⟩, ?_, (h.comm ⟨g, hgA⟩).symm⟩
        change (⟨g, hgA⟩ : A) ∈ f ⁻¹' U
        rw [← hWU]
        exact hg.1
      · exact Or.inr ⟨hg, hgA⟩
  refine ⟨Ut, h.isOpen _ (by rw [h1]; exact hU) (by rw [h2]; exact hG),
    Or.inl ⟨z, hzC, rfl⟩, ?_⟩
  rintro p (⟨x, -, rfl⟩ | ⟨g, hg, rfl⟩) hp
  · exact absurd ⟨x, rfl⟩ hp
  · refine ⟨g, ?_, hg.2, rfl⟩
    rcases hg.1.2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

/-- Separation when both points lie in `X`. -/
lemma sep_X_X (M : CompHaus.{u}) (a b : C(M, P)) {m : M} {x y : X} (hx : a m = qX x)
    (hy : b m = qX y) (hxy : x ≠ y) :
    ∃ O : Set M, IsOpen O ∧ m ∈ O ∧ ∀ m' ∈ O, a m' ≠ b m' := by
  classical
  have := h.t2
  have hT1 : ∀ z : X, IsClosed ({z} : Set X) := IsWeakHausdorff.isClosed_singleton h.hX
  set K : Set P := Set.range a ∪ Set.range b
  have hK : IsCompact K := (isCompact_range a.continuous).union (isCompact_range b.continuous)
  set Fi := {i | ∃ β, κ β = i ∧ β ∉ A ∧ qB β ∈ K}
  have hFi : Fi.Finite := h.finite_pieces hK
  set BF := κ ⁻¹' Fi
  have hBF : BF = ⋃ i ∈ Fi, κ ⁻¹' {i} := by ext; simp [BF]
  have hBFc : IsCompact BF := by
    rw [hBF]; exact hFi.isCompact_biUnion fun i _ => h.compact i
  have hBFcl : IsClosed BF := by
    rw [hBF]; exact hFi.isClosed_biUnion fun i _ => (h.clopen i).isClosed
  let E : X → Set B := fun z => Subtype.val '' (f ⁻¹' {z}) ∩ BF
  have hEc : ∀ z, IsCompact (E z) := fun z => hBFc.of_isClosed_subset
    ((h.closedA.isClosedMap_subtype_val _ ((hT1 z).preimage f.continuous)).inter hBFcl)
    inter_subset_right
  have hEd : Disjoint (E x) (E y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a1, ha1, rfl⟩, -⟩ ⟨⟨a2, ha2, he⟩, -⟩
    have : a2 = a1 := Subtype.ext he
    subst this
    exact hxy ((Set.mem_singleton_iff.1 ha1).symm.trans (Set.mem_singleton_iff.1 ha2))
  obtain ⟨U0, U0', hU0, hU0', hxU0, hyU0', hUU⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hEc x) (hEc y) hEd
  obtain ⟨Ut, hUt, hxUt, hUtc⟩ := h.exists_nhd_X hBFc hBFcl hU0 x hxU0
  obtain ⟨Ut', hUt', hyUt', hUtc'⟩ := h.exists_nhd_X hBFc hBFcl hU0' y hyU0'
  -- the part where both values lie in `X`
  set Z' : Set M := a ⁻¹' Set.range qX ∩ b ⁻¹' Set.range qX
  have hZ' : IsClosed Z' := (h.isClosed_range_qX.preimage a.continuous).inter
    (h.isClosed_range_qX.preimage b.continuous)
  have : CompactSpace Z' := isCompact_iff_compactSpace.1 hZ'.isCompact
  let a' : Z' → X := fun z => Classical.choose z.2.1
  let b' : Z' → X := fun z => Classical.choose z.2.2
  have ha' : ∀ z, qX (a' z) = a z := fun z => Classical.choose_spec z.2.1
  have hb' : ∀ z, qX (b' z) = b z := fun z => Classical.choose_spec z.2.2
  have hemb := h.isClosedEmbedding_qX.isEmbedding
  have ca : Continuous a' := by
    rw [hemb.continuous_iff]
    have : (qX ∘ a') = fun z : Z' => a z := funext ha'
    rw [this]; exact a.continuous.comp continuous_subtype_val
  have cb : Continuous b' := by
    rw [hemb.continuous_iff]
    have : (qX ∘ b') = fun z : Z' => b z := funext hb'
    rw [this]; exact b.continuous.comp continuous_subtype_val
  have hDZ : IsClosed ({m' | a m' = b m'} ∩ Z') := by
    have e : {m' | a m' = b m'} ∩ Z' = Subtype.val '' {z : Z' | a' z = b' z} := by
      ext m'
      constructor
      · rintro ⟨he, hz⟩
        refine ⟨⟨m', hz⟩, h.injX ?_, rfl⟩
        rw [ha', hb']; exact he
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, z.2⟩
        change a z = b z
        rw [← ha', ← hb']; exact congrArg qX hz
    rw [e]
    exact hZ'.isClosedMap_subtype_val _
      (IsWeakHausdorff.eqClosed h.hX (CompHaus.of Z') ⟨a', ca⟩ ⟨b', cb⟩)
  refine ⟨({m' | a m' = b m'} ∩ Z')ᶜ ∩ a ⁻¹' Ut ∩ b ⁻¹' Ut',
    (hDZ.isOpen_compl.inter (hUt.preimage a.continuous)).inter (hUt'.preimage b.continuous),
    ⟨⟨fun hm => ?_, by rw [Set.mem_preimage, hx]; exact hxUt⟩,
      by rw [Set.mem_preimage, hy]; exact hyUt'⟩, ?_⟩
  · exact hxy (h.injX (by rw [← hx, ← hy]; exact hm.1))
  · rintro m' ⟨⟨hmD, hmU⟩, hmU'⟩ he
    by_cases hp : a m' ∈ Set.range qX
    · exact hmD ⟨he, hp, by rw [Set.mem_preimage, ← he]; exact hp⟩
    · obtain ⟨g, hg1, hgA, hga⟩ := hUtc _ hmU hp
      obtain ⟨g', hg1', hgA', hgb⟩ := hUtc' _ hmU' (by rw [← he]; exact hp)
      have hgg := h.BB g g' (hga.trans (he.trans hgb.symm)) hgA
      subst hgg
      have hgBF : g ∈ BF := ⟨g, rfl, hgA, by rw [hga]; exact Or.inl ⟨m', rfl⟩⟩
      rcases hg1 with hg1 | hg1
      · rcases hg1' with hg1' | hg1'
        · exact Set.disjoint_left.1 hUU hg1 hg1'
        · exact hg1' hgBF
      · exact hg1 hgBF

/-- **Attaching cells to a weak Hausdorff space**: equalizers of compact Hausdorff tests into
`P = X ∪_A B` are closed. -/
theorem eqClosed : EqClosed P := by
  intro M a b
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro m hm
  have hne : a m ≠ b m := hm
  have key : ∃ O : Set M, IsOpen O ∧ m ∈ O ∧ ∀ m' ∈ O, a m' ≠ b m' := by
    rcases h.cases_point (a m) with ⟨x, hx⟩ | ⟨β, hβ, hβa⟩ <;>
      rcases h.cases_point (b m) with ⟨y, hy⟩ | ⟨β', hβ', hβb⟩
    · exact h.sep_X_X M a b hx.symm hy.symm (fun e => hne (by rw [← hx, ← hy, e]))
    · obtain ⟨O, h1, h2, h3⟩ := h.sep_cell_X b a hβ' hβb.symm ⟨x, hx⟩
      exact ⟨O, h1, h2, fun m' hm' e => h3 m' hm' e.symm⟩
    · exact h.sep_cell_X a b hβ hβa.symm ⟨y, hy⟩
    · exact h.sep_cell_cell a b hβ hβ' hβa.symm hβb.symm hne
  obtain ⟨O, hO, hmO, hOD⟩ := key
  exact ⟨O, fun m' hm' he => hOD m' hm' he, hO, hmO⟩

/-- `P` is weak Hausdorff when it is compactly generated. -/
theorem isWeakHausdorff [UCompactlyGeneratedSpace.{u} P] : IsWeakHausdorff P :=
  isWeakHausdorff_of_eqClosed h.eqClosed

end AttachData

end Attach

end StableAdams.GammaSpaceHomotopyTheory.TopModel
