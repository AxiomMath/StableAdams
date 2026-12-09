module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import StableAdams.Topology.CWComplex.Classical.Cylinder
import StableAdams.Topology.CWComplex.Classical.CGWHProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Attaching a CW complex along a cellular map from a subcomplex

Let `K` be a CW complex in a Hausdorff space `X` (Mathlib `Topology.CWComplex`), `L` a
subcomplex, `Cs` a CW complex in a Hausdorff space `Y`, and `φ : X → Y` continuous on `L`,
`φ(L) ⊆ Cs`, *cellular* on `L` (`IsCellularOn`: each closed cell of `L` of dimension `n` goes
into the `n`-skeleton of `Cs`). Let `πK : X → Q`, `πC : Y → Q` present `Q` as the adjunction
space `Cs ∪_φ K` (`IsAdjunction`): continuous on `K` resp. `Cs`, `πK = πC ∘ φ` on `L`, injective
on `K \ L` resp. `Cs`, with disjoint images there, jointly surjective, and `Q` carries the
quotient (weak) topology: a set is closed as soon as its preimages in `K` and `Cs` are.

Then `Q` carries the CW structure `cwComplex` whose `n`-cells are the `n`-cells of `Cs`
(characteristic maps `πC ∘ χ`) and the `n`-cells of `K` not in `L` (characteristic maps
`πK ∘ χ`); the image of `Cs` and, more generally, `πK(K₁) ∪ πC(C₁)` for subcomplexes `K₁ ⊆ K`,
`C₁ ⊆ Cs` with `φ(K₁ ∩ L) ⊆ C₁`, are subcomplexes (`imageSubcomplex`).

* closure finiteness: a frontier cell in `L` is sent by `φ` onto a compact subset of the
  `m`-skeleton of `Cs` (`m < n`), which meets only finitely many open cells
  (`RelativeCategoryHammocks.CWProduct.finite_setOf_nonempty_inter_openCell_of_isCompact`, adapted from Tau Ceti), all of
  dimension `≤ m`;
* weak topology: closed-cell tests on `Q` give closed-cell tests on `Cs` (images of compact
  sets) and on `K` (cells outside `L` by compactness, cells in `L` through `φ`);
* the inverse characteristic maps are continuous since `πC` is a closed embedding on `Cs` and
  `πK` an open embedding on `K \ L` (both from the weak topology).

Hausdorffness of `Q` is not part of this file (it is proved for the reduced mapping cylinder from
the closed HEP pushout, `t2Space_cyl`); it is only assumed for the subcomplex
constructor (`Subcomplex.mk'`).
-/

open Topology Set Metric

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.AdjCW

open Topology.RelCWComplex

/-! ### Injective characteristic maps -/

section Char

variable {Q : Type*} [TopologicalSpace Q] {X : Type*} [TopologicalSpace X]

/-- The partial equivalence of a map injective on the open ball. -/
def charPE {n : ℕ} (g : (Fin n → ℝ) → Q) (hg : InjOn g (ball 0 1)) :
    PartialEquiv (Fin n → ℝ) Q :=
  hg.toPartialEquiv g (ball 0 1)

@[simp] lemma charPE_coe {n : ℕ} (g : (Fin n → ℝ) → Q) (hg : InjOn g (ball 0 1)) :
    ⇑(charPE g hg) = g := rfl

lemma charPE_source {n : ℕ} (g : (Fin n → ℝ) → Q) (hg : InjOn g (ball 0 1)) :
    (charPE g hg).source = ball 0 1 := rfl

lemma charPE_target {n : ℕ} (g : (Fin n → ℝ) → Q) (hg : InjOn g (ball 0 1)) :
    (charPE g hg).target = g '' ball 0 1 := rfl

/-- The inverse of `ι ∘ m` is continuous on the image of the ball when `ι` is an embedding on a
set containing the open cell and `m⁻¹` is continuous on the open cell. -/
lemma continuousOn_charPE_symm {n : ℕ} {S : Set X} (ι : X → Q) (hι : IsEmbedding (S.domRestrict ι))
    (m : PartialEquiv (Fin n → ℝ) X) (hsrc : m.source = ball 0 1)
    (hm : ContinuousOn m.symm m.target) (hS : m '' ball 0 1 ⊆ S)
    (hg : InjOn (ι ∘ m) (ball 0 1)) :
    ContinuousOn (charPE (ι ∘ m) hg).symm ((ι ∘ m) '' ball 0 1) := by
  classical
  let e := hι.toHomeomorph
  have hmem : ∀ x ∈ ball (0 : Fin n → ℝ) 1, m x ∈ S := fun x hx => hS (mem_image_of_mem _ hx)
  have hrange : ∀ z ∈ (ι ∘ m) '' ball 0 1, z ∈ range (S.domRestrict ι) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨m x, hmem x hx⟩, rfl⟩
  let F : Q → (Fin n → ℝ) := fun z =>
    if h : z ∈ range (S.domRestrict ι) then m.symm (e.symm ⟨z, h⟩ : X) else 0
  have hF : EqOn (charPE (ι ∘ m) hg).symm F ((ι ∘ m) '' ball 0 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (charPE (ι ∘ m) hg).symm ((ι ∘ m) x) = x :=
      (charPE (ι ∘ m) hg).left_inv (by rw [charPE_source]; exact hx)
    rw [h1]
    simp only [F, dite_eq_left (hrange _ ⟨x, hx, rfl⟩)]
    have h2 : e.symm ⟨(ι ∘ m) x, hrange _ ⟨x, hx, rfl⟩⟩ = ⟨m x, hmem x hx⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    rw [h2]
    exact (m.left_inv (by rw [hsrc]; exact hx)).symm
  refine ContinuousOn.congr ?_ hF
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : ((ι ∘ m) '' ball 0 1).domRestrict F =
      fun z => m.symm (e.symm ⟨z.1, hrange z.1 z.2⟩ : X) := by
    funext z
    exact dite_eq_left (hrange z.1 z.2)
  rw [heq]
  refine hm.comp_continuous ?_ ?_
  · exact continuous_subtype_val.comp (e.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  · rintro ⟨_, x, hx, rfl⟩
    have h2 : e.symm ⟨(ι ∘ m) x, hrange _ ⟨x, hx, rfl⟩⟩ = ⟨m x, hmem x hx⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change ((e.symm ⟨(ι ∘ m) x, _⟩ : S) : X) ∈ m.target
    rw [h2]
    exact m.map_source (by rw [hsrc]; exact hx)

end Char

/-! ### Adjunction data -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] {K : Set X} [CWComplex K]
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {Cs : Set Y} [CWComplex Cs]
  {Q : Type u} [TopologicalSpace Q]

/-- `φ` is cellular on the subcomplex `L`: every closed `n`-cell of `L` goes into the `n`-skeleton
of `Cs`. -/
def IsCellularOn (L : Subcomplex K) (φ : X → Y) (Cs : Set Y) [CWComplex Cs] : Prop :=
  ∀ (n : ℕ) (j : cell K n), j ∈ L.I n → MapsTo φ (closedCell n j) (skeleton Cs n : Set Y)

/-- `πK`, `πC` present `Q` as the adjunction space `Cs ∪_φ K` (with the weak topology). -/
structure IsAdjunction (L : Subcomplex K) (φ : X → Y) (πK : X → Q) (πC : Y → Q) : Prop where
  contK : ContinuousOn πK K
  contC : ContinuousOn πC Cs
  contφ : ContinuousOn φ L
  mapsφ : MapsTo φ L Cs
  glue : ∀ x ∈ (L : Set X), πK x = πC (φ x)
  injC : InjOn πC Cs
  injK : InjOn πK (K \ L)
  disj : ∀ x ∈ K \ (L : Set X), ∀ y ∈ Cs, πK x ≠ πC y
  cover : ∀ q, (∃ x ∈ K, πK x = q) ∨ (∃ y ∈ Cs, πC y = q)
  closed : ∀ S : Set Q, IsClosed (πK ⁻¹' S ∩ K) → IsClosed (πC ⁻¹' S ∩ Cs) → IsClosed S

variable {L : Subcomplex K} {φ : X → Y} {πK : X → Q} {πC : Y → Q}

namespace IsAdjunction

variable (hQ : IsAdjunction (Cs := Cs) L φ πK πC)
include hQ

lemma L_subset : (L : Set X) ⊆ K := L.subset_complex

/-- `πK x` lies in `πC(Cs)` iff `x ∈ L` (for `x ∈ K`). -/
lemma mem_L_of_eq {x : X} (hx : x ∈ K) {y : Y} (hy : y ∈ Cs) (h : πK x = πC y) :
    x ∈ (L : Set X) := by
  by_contra hL
  exact hQ.disj x ⟨hx, hL⟩ y hy h

lemma eq_of_eq_K {x x' : X} (hx : x ∈ K \ (L : Set X)) (hx' : x' ∈ K) (h : πK x' = πK x) :
    x' = x := by
  by_cases hL : x' ∈ (L : Set X)
  · exact absurd (h.symm.trans (hQ.glue x' hL)) (hQ.disj x hx _ (hQ.mapsφ hL))
  · exact hQ.injK ⟨hx', hL⟩ hx h

/-- `πC` is an embedding on `Cs` (indeed a closed one). -/
lemma isEmbedding_C : IsEmbedding (Cs.domRestrict πC) := by
  have hCcl : IsClosed Cs := RelCWComplex.isClosed
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hQ.contC.domRestrict) (fun y y' h => Subtype.ext (hQ.injC y.2 y'.2 h)) ?_).isEmbedding
  intro T hT
  obtain ⟨T', hT', rfl⟩ := isClosed_induced_iff.1 hT
  have hT'' : IsClosed (T' ∩ Cs) := hT'.inter hCcl
  have himg : Cs.domRestrict πC '' (Subtype.val ⁻¹' T') = πC '' (T' ∩ Cs) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.1, ⟨hy, y.2⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyC⟩, rfl⟩; exact ⟨⟨y, hyC⟩, hy, rfl⟩
  rw [himg]
  refine hQ.closed _ ?_ ?_
  · have : πK ⁻¹' (πC '' (T' ∩ Cs)) ∩ K = (L : Set X) ∩ φ ⁻¹' (T' ∩ Cs) := by
      ext x
      constructor
      · rintro ⟨⟨y, ⟨hyT, hyC⟩, hyx⟩, hxK⟩
        have hxL := hQ.mem_L_of_eq hxK hyC hyx.symm
        refine ⟨hxL, ?_⟩
        have := hQ.injC (hQ.mapsφ hxL) hyC ((hQ.glue x hxL).symm.trans hyx.symm)
        change φ x ∈ T' ∩ Cs
        rw [this]; exact ⟨hyT, hyC⟩
      · rintro ⟨hxL, hφ⟩
        exact ⟨⟨φ x, hφ, (hQ.glue x hxL).symm⟩, hQ.L_subset hxL⟩
    rw [this]
    exact hQ.contφ.preimage_isClosed_of_isClosed L.closed hT''
  · have : πC ⁻¹' (πC '' (T' ∩ Cs)) ∩ Cs = T' ∩ Cs := by
      ext y
      constructor
      · rintro ⟨⟨y', hy', hyy⟩, hyC⟩
        rw [hQ.injC hy'.2 hyC hyy] at hy'
        exact hy'
      · intro hy; exact ⟨⟨y, hy, rfl⟩, hy.2⟩
    rw [this]; exact hT''

/-- `πK` is an embedding on `K \ L` (indeed an open one). -/
lemma isEmbedding_K : IsEmbedding ((K \ (L : Set X)).domRestrict πK) := by
  have hKcl : IsClosed K := RelCWComplex.isClosed
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((hQ.contK.mono sdiff_subset).domRestrict) (fun x x' h => Subtype.ext (hQ.injK x.2 x'.2 h))
    ?_).isEmbedding
  intro U hU
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have himg : (K \ (L : Set X)).domRestrict πK '' (Subtype.val ⁻¹' U') =
      πK '' (U' ∩ (K \ (L : Set X))) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩; exact ⟨⟨x, hxK⟩, hx, rfl⟩
  rw [himg, ← isClosed_compl_iff]
  refine hQ.closed _ ?_ ?_
  · have : πK ⁻¹' (πK '' (U' ∩ (K \ (L : Set X))))ᶜ ∩ K = K ∩ (U'ᶜ ∪ (L : Set X)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_union]
      constructor
      · rintro ⟨hx, hxK⟩
        refine ⟨hxK, ?_⟩
        by_contra h
        push_neg at h
        exact hx ⟨x, ⟨h.1, hxK, h.2⟩, rfl⟩
      · rintro ⟨hxK, hx⟩
        refine ⟨?_, hxK⟩
        rintro ⟨x', ⟨hx'U, hx'⟩, hxx'⟩
        have := hQ.eq_of_eq_K hx' hxK hxx'.symm
        subst this
        rcases hx with h | h
        · exact h hx'U
        · exact hx'.2 h
    rw [this]
    exact hKcl.inter (hU'.isClosed_compl.union L.closed)
  · have : πC ⁻¹' (πK '' (U' ∩ (K \ (L : Set X))))ᶜ ∩ Cs = Cs := by
      refine inter_eq_right.2 fun y hy => ?_
      rintro ⟨x, ⟨-, hx⟩, hxy⟩
      exact hQ.disj x hx y hy hxy
    rw [this]; exact RelCWComplex.isClosed

end IsAdjunction

/-! ### The cells -/

variable (hQ : IsAdjunction (Cs := Cs) L φ πK πC)

variable (L Cs) in
/-- The cells of `Q`: the cells of `Cs`, and the cells of `K` outside `L`. -/
abbrev QCell (n : ℕ) : Type u := cell Cs n ⊕ {c : cell K n // c ∉ L.I n}

lemma map_mem_K {n : ℕ} (c : cell K n) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    map n c x ∈ K :=
  closedCell_subset_complex n c (mem_image_of_mem _ hx)

lemma map_mem_C {n : ℕ} (c : cell Cs n) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    map n c x ∈ Cs :=
  closedCell_subset_complex n c (mem_image_of_mem _ hx)

lemma map_notMem_L {n : ℕ} {c : cell K n} (hc : c ∉ L.I n) {x : Fin n → ℝ}
    (hx : x ∈ ball 0 1) : map n c x ∉ (L : Set X) := fun h =>
  (L.disjoint_openCell_subcomplex_of_not_mem hc).notMem_of_mem_left (mem_image_of_mem _ hx) h

lemma map_mem_KL {n : ℕ} {c : cell K n} (hc : c ∉ L.I n) {x : Fin n → ℝ}
    (hx : x ∈ ball 0 1) : map n c x ∈ K \ (L : Set X) :=
  ⟨map_mem_K c (ball_subset_closedBall hx), map_notMem_L hc hx⟩

include hQ in
lemma injOn_chiC {n : ℕ} (c : cell Cs n) : InjOn (πC ∘ map n c) (ball 0 1) := by
  intro x hx x' hx' h
  have hs := (RelCWComplex.source_eq n c).symm
  exact (map n c).injOn (hs ▸ hx) (hs ▸ hx')
    (hQ.injC (map_mem_C c (ball_subset_closedBall hx)) (map_mem_C c (ball_subset_closedBall hx')) h)

include hQ in
lemma injOn_chiK {n : ℕ} (c : {c : cell K n // c ∉ L.I n}) :
    InjOn (πK ∘ map n c.1) (ball 0 1) := by
  intro x hx x' hx' h
  have hs := (RelCWComplex.source_eq n c.1).symm
  exact (map n c.1).injOn (hs ▸ hx) (hs ▸ hx')
    (hQ.injK (map_mem_KL c.2 hx) (map_mem_KL c.2 hx') h)

/-- The characteristic maps of `Q`. -/
def qmap (n : ℕ) : QCell Cs L n → PartialEquiv (Fin n → ℝ) Q
  | .inl c => charPE (πC ∘ map n c) (injOn_chiC hQ c)
  | .inr c => charPE (πK ∘ map n c.1) (injOn_chiK hQ c)

lemma qmap_inl {n : ℕ} (c : cell Cs n) : ⇑(qmap hQ n (.inl c)) = πC ∘ map n c := rfl

lemma qmap_inr {n : ℕ} (c : {c : cell K n // c ∉ L.I n}) :
    ⇑(qmap hQ n (.inr c)) = πK ∘ map n c.1 := rfl

lemma qmap_image_inl {n : ℕ} (c : cell Cs n) (s : Set (Fin n → ℝ)) :
    qmap hQ n (.inl c) '' s = πC '' (map n c '' s) := by
  rw [qmap_inl, image_comp]

lemma qmap_image_inr {n : ℕ} (c : {c : cell K n // c ∉ L.I n}) (s : Set (Fin n → ℝ)) :
    qmap hQ n (.inr c) '' s = πK '' (map n c.1 '' s) := by
  rw [qmap_inr, image_comp]

lemma continuousOn_qmap (n : ℕ) (c : QCell Cs L n) :
    ContinuousOn (qmap hQ n c) (closedBall 0 1) := by
  rcases c with c | c
  · rw [qmap_inl]
    exact hQ.contC.comp (RelCWComplex.continuousOn n c) fun x hx => map_mem_C c hx
  · rw [qmap_inr]
    exact hQ.contK.comp (RelCWComplex.continuousOn n c.1) fun x hx => map_mem_K c.1 hx

lemma continuousOn_qmap_symm (n : ℕ) (c : QCell Cs L n) :
    ContinuousOn (qmap hQ n c).symm (qmap hQ n c).target := by
  rcases c with c | c
  · exact continuousOn_charPE_symm πC hQ.isEmbedding_C (map n c) (RelCWComplex.source_eq n c)
      (RelCWComplex.continuousOn_symm n c) (fun _ ⟨x, hx, h⟩ => h ▸ map_mem_C c
        (ball_subset_closedBall hx)) (injOn_chiC hQ c)
  · exact continuousOn_charPE_symm πK hQ.isEmbedding_K (map n c.1)
      (RelCWComplex.source_eq n c.1) (RelCWComplex.continuousOn_symm n c.1)
      (fun _ ⟨x, hx, h⟩ => h ▸ map_mem_KL c.2 hx) (injOn_chiK hQ c)

lemma pairwiseDisjoint_qmap :
    (univ : Set (Σ n, QCell Cs L n)).PairwiseDisjoint
      (fun ni => qmap hQ ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, c | c⟩ - ⟨m, c' | c'⟩ - hne
  · simp only [Function.onFun]
    rw [qmap_image_inl, qmap_image_inl, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    have hpC := openCell_subset_complex n c hp
    have hp'C := openCell_subset_complex m c' hp'
    have := hQ.injC hp'C hpC he
    subst this
    have hσ := eq_of_not_disjoint_openCell (C := Cs) (n := n) (j := c) (m := m) (i := c')
      (Set.not_disjoint_iff.2 ⟨_, hp, hp'⟩)
    simp only [Sigma.mk.inj_iff] at hσ
    obtain ⟨rfl, hσ⟩ := hσ
    obtain rfl := eq_of_heq hσ
    exact hne rfl
  · simp only [Function.onFun]
    rw [qmap_image_inl, qmap_image_inr, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', ⟨x, hx, rfl⟩, he⟩
    exact hQ.disj _ (map_mem_KL c'.2 hx) p (openCell_subset_complex n c hp) he
  · simp only [Function.onFun]
    rw [qmap_image_inr, qmap_image_inl, Set.disjoint_left]
    rintro _ ⟨p, ⟨x, hx, rfl⟩, rfl⟩ ⟨p', hp', he⟩
    exact hQ.disj _ (map_mem_KL c.2 hx) p' (openCell_subset_complex m c' hp') he.symm
  · simp only [Function.onFun]
    rw [qmap_image_inr, qmap_image_inr, Set.disjoint_left]
    rintro _ ⟨p, ⟨x, hx, rfl⟩, rfl⟩ ⟨p', ⟨x', hx', rfl⟩, he⟩
    have := hQ.injK (map_mem_KL c'.2 hx') (map_mem_KL c.2 hx) he
    have hσ := eq_of_not_disjoint_openCell (C := K) (n := n) (j := c.1) (m := m) (i := c'.1)
      (Set.not_disjoint_iff.2 ⟨_, ⟨x, hx, rfl⟩, ⟨x', hx', this⟩⟩)
    obtain ⟨c, hc⟩ := c
    obtain ⟨c', hc'⟩ := c'
    simp only [Sigma.mk.inj_iff] at hσ
    obtain ⟨rfl, hσ⟩ := hσ
    obtain rfl := eq_of_heq hσ
    exact hne rfl

/-! ### Closure finiteness -/

/-- The finitely many cells of `Q` covering the frontier of an old cell. -/
lemma mapsTo_frontier {n : ℕ} (hcell : IsCellularOn L φ Cs) (S : Set X)
    (I : Π m, Finset (cell K m)) (hS : S ⊆ ⋃ (m < n) (j ∈ I m), closedCell m j) (hSK : S ⊆ K) :
    ∃ J : Π m, Finset (QCell Cs L m),
      πK '' S ⊆ ⋃ (m < n) (j ∈ J m), qmap hQ m j '' closedBall 0 1 := by
  classical
  -- the finite set of `K`-cells used
  let T0 : Set (Σ m, cell K m) := ⋃ m ∈ Finset.range n, (fun j => (⟨m, j⟩ : Σ m, cell K m)) ''
    (I m : Set (cell K m))
  have hT0 : T0.Finite :=
    (Finset.range n).finite_toSet.biUnion fun m _ => (I m).finite_toSet.image _
  -- the `Cs`-cells met by the images of the `L`-cells
  let T1 : Set (Σ m, cell Cs m) := ⋃ a ∈ T0, if a.2 ∈ L.I a.1 then
    {b | (φ '' closedCell a.1 a.2 ∩ openCell b.1 b.2).Nonempty} else ∅
  have hT1 : T1.Finite := by
    refine hT0.biUnion fun a _ => ?_
    split_ifs with h
    · refine StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.finite_setOf_nonempty_inter_openCell_of_isCompact (C := Cs) (D := ∅) ?_
      exact isCompact_closedCell.image_of_continuousOn
        (hQ.contφ.mono (L.closedCell_subset_of_mem h))
    · exact finite_empty
  let s : Set (Σ m, QCell Cs L m) :=
    ((fun b => (⟨b.1, .inl b.2⟩ : Σ m, QCell Cs L m)) '' T1) ∪
      (⋃ a ∈ T0, if h : a.2 ∈ L.I a.1 then ∅ else {⟨a.1, .inr ⟨a.2, h⟩⟩})
  have hs : s.Finite := by
    refine (hT1.image _).union (hT0.biUnion fun a _ => ?_)
    split_ifs
    · exact finite_empty
    · exact finite_singleton _
  have hT0lt : ∀ a ∈ T0, a.1 < n := by
    intro a ha
    simp only [T0, mem_iUnion, mem_image, Finset.mem_range] at ha
    obtain ⟨m, hm, j, -, rfl⟩ := ha
    exact hm
  have hlt : ∀ b ∈ s, b.1 < n := by
    rintro b (⟨b', hb', rfl⟩ | hb)
    · simp only [T1, mem_iUnion] at hb'
      obtain ⟨a, ha, hb'⟩ := hb'
      split_ifs at hb' with hL
      · obtain ⟨_, ⟨p, hp, rfl⟩, hpo⟩ := hb'
        have h1 := hcell a.1 a.2 hL hp
        rw [SetLike.mem_coe, CWComplex.mem_skeleton_iff] at h1
        obtain ⟨m', hm', j', hj'⟩ := h1
        have h2 := eq_of_not_disjoint_openCell (C := Cs) (n := m') (j := j') (m := b'.1)
          (i := b'.2) (Set.not_disjoint_iff.2 ⟨_, hj', hpo⟩)
        have : b'.1 = m' := (congrArg Sigma.fst h2).symm
        change b'.1 < n
        rw [this]
        exact lt_of_le_of_lt (by exact_mod_cast hm') (hT0lt a ha)
      · exact absurd hb' (notMem_empty _)
    · simp only [mem_iUnion] at hb
      obtain ⟨a, ha, hb⟩ := hb
      split_ifs at hb
      · exact absurd hb (notMem_empty _)
      · rw [mem_singleton_iff] at hb
        subst hb
        exact hT0lt a ha
  refine StableAdams.ArithmeticFractureSquare.CWCylinder.exists_finset_of_finite (fun m j => qmap hQ m j '' closedBall 0 1) n s hs hlt
    ?_
  rintro _ ⟨p, hp, rfl⟩
  have hpK := hSK hp
  obtain ⟨m, hm, j, hj, hpj⟩ := by simpa only [mem_iUnion, exists_prop] using hS hp
  have ha : (⟨m, j⟩ : Σ m, cell K m) ∈ T0 := by
    simp only [T0, mem_iUnion, mem_image, Finset.mem_range]
    exact ⟨m, hm, j, hj, rfl⟩
  simp only [mem_iUnion, exists_prop]
  by_cases hL : j ∈ L.I m
  · have hpL : p ∈ (L : Set X) := L.closedCell_subset_of_mem hL hpj
    have h1 := hcell m j hL hpj
    rw [SetLike.mem_coe, CWComplex.mem_skeleton_iff] at h1
    obtain ⟨m', -, j', hj'⟩ := h1
    refine ⟨⟨m', .inl j'⟩, Or.inl ⟨⟨m', j'⟩, ?_, rfl⟩, ?_⟩
    · simp only [T1, mem_iUnion]
      refine ⟨⟨m, j⟩, ha, ?_⟩
      rw [ite_eq_left hL]
      exact ⟨φ p, ⟨p, hpj, rfl⟩, hj'⟩
    · change πK p ∈ qmap hQ m' (.inl j') '' closedBall 0 1
      rw [qmap_image_inl, hQ.glue p hpL]
      exact mem_image_of_mem _ (openCell_subset_closedCell m' j' hj')
  · refine ⟨⟨m, .inr ⟨j, hL⟩⟩, Or.inr ?_, ?_⟩
    · simp only [mem_iUnion]
      refine ⟨⟨m, j⟩, ha, ?_⟩
      rw [dite_eq_right hL]
      exact mem_singleton _
    · change πK p ∈ qmap hQ m (.inr ⟨j, hL⟩) '' closedBall 0 1
      rw [qmap_image_inr]
      exact mem_image_of_mem _ hpj

lemma mapsTo_qmap (hcell : IsCellularOn L φ Cs) (n : ℕ) (c : QCell Cs L n) :
    ∃ I : Π m, Finset (QCell Cs L m), MapsTo (qmap hQ n c) (Metric.sphere 0 1)
      (⋃ (m < n) (j ∈ I m), qmap hQ m j '' closedBall 0 1) := by
  classical
  rcases c with c | c
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo n c
    refine ⟨fun m => (I m).map ⟨Sum.inl, Sum.inl_injective⟩, fun x hx => ?_⟩
    have := hI hx
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨m, hm, j, hj, hxj⟩ := this
    refine ⟨m, hm, .inl j, Finset.mem_map_of_mem _ hj, ?_⟩
    rw [qmap_image_inl]
    exact ⟨_, hxj, rfl⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo n c.1
    obtain ⟨J, hJ⟩ := mapsTo_frontier hQ hcell (map n c.1 '' Metric.sphere 0 1) I
      (image_subset_iff.2 hI) (fun _ ⟨x, hx, h⟩ => h ▸ map_mem_K c.1 (sphere_subset_closedBall hx))
    refine ⟨J, fun x hx => ?_⟩
    rw [qmap_inr]
    exact hJ ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-! ### The weak topology -/

omit [T2Space X] [CWComplex K] [T2Space Y] [CWComplex Cs] in
/-- Closed-cell test through a map continuous near the cell. -/
lemma isClosed_inter_closedCell_aux {W : Type u} [TopologicalSpace W] [T2Space W] {Cw : Set W}
    [CWComplex Cw] (ι : W → Q) (Z : Set W) {n : ℕ} (j : cell Cw n) (hZ : closedCell n j ⊆ Z)
    (hι : ContinuousOn ι Z) (S : Set Q)
    (h : IsClosed (S ∩ (ι ∘ map n j) '' closedBall 0 1)) :
    IsClosed (ι ⁻¹' S ∩ Z ∩ closedCell n j) := by
  have hg : ContinuousOn (ι ∘ map n j) (closedBall 0 1) :=
    hι.comp (RelCWComplex.continuousOn n j) fun x hx => hZ (mem_image_of_mem _ hx)
  let Kc : Set (Fin n → ℝ) := closedBall 0 1 ∩ (ι ∘ map n j) ⁻¹' (S ∩ (ι ∘ map n j) ''
    closedBall 0 1)
  have hKcl : IsClosed Kc := hg.preimage_isClosed_of_isClosed isClosed_closedBall h
  have hK : IsCompact Kc := (isCompact_closedBall 0 1).of_isClosed_subset hKcl inter_subset_left
  have : ι ⁻¹' S ∩ Z ∩ closedCell n j = map n j '' Kc := by
    ext y
    constructor
    · rintro ⟨⟨hyS, -⟩, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hyS, mem_image_of_mem _ hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxS, -⟩, rfl⟩
      exact ⟨⟨hxS, hZ (mem_image_of_mem _ hx)⟩, x, hx, rfl⟩
  rw [this]
  exact (hK.image_of_continuousOn ((RelCWComplex.continuousOn n j).mono
    inter_subset_left)).isClosed

lemma isClosed_C_part (S : Set Q) (hS : ∀ n j, IsClosed (S ∩ qmap hQ n j '' closedBall 0 1)) :
    IsClosed (πC ⁻¹' S ∩ Cs) := by
  refine (CWComplex.closed Cs _ inter_subset_right).2 fun n j => ?_
  exact isClosed_inter_closedCell_aux πC Cs j (closedCell_subset_complex n j) hQ.contC S
    (hS n (.inl j))

lemma isClosed_K_part (S : Set Q) (hS : ∀ n j, IsClosed (S ∩ qmap hQ n j '' closedBall 0 1)) :
    IsClosed (πK ⁻¹' S ∩ K) := by
  have hC := isClosed_C_part hQ S hS
  refine (CWComplex.closed K _ inter_subset_right).2 fun n j => ?_
  by_cases hj : j ∈ L.I n
  · have hsub := L.closedCell_subset_of_mem hj
    have : πK ⁻¹' S ∩ K ∩ closedCell n j = closedCell n j ∩ φ ⁻¹' (πC ⁻¹' S ∩ Cs) := by
      ext x
      constructor
      · rintro ⟨⟨hxS, -⟩, hx⟩
        refine ⟨hx, ?_, hQ.mapsφ (hsub hx)⟩
        change πC (φ x) ∈ S
        rw [← hQ.glue x (hsub hx)]
        exact hxS
      · rintro ⟨hx, hxS, -⟩
        refine ⟨⟨?_, closedCell_subset_complex n j hx⟩, hx⟩
        change πK x ∈ S
        rw [hQ.glue x (hsub hx)]
        exact hxS
    rw [this]
    exact (hQ.contφ.mono hsub).preimage_isClosed_of_isClosed isClosed_closedCell hC
  · exact isClosed_inter_closedCell_aux πK K j (closedCell_subset_complex n j) hQ.contK S
      (hS n (.inr ⟨j, hj⟩))

lemma closed_qmap (S : Set Q) (hS : ∀ n j, IsClosed (S ∩ qmap hQ n j '' closedBall 0 1)) :
    IsClosed S :=
  hQ.closed S (isClosed_K_part hQ S hS) (isClosed_C_part hQ S hS)

lemma mem_C_cell {y : Y} (hy : y ∈ Cs) : ∃ n j, πC y ∈ qmap hQ n (.inl j) '' closedBall 0 1 := by
  have : y ∈ ⋃ (n : ℕ) (j : cell Cs n), closedCell n j := (CWComplex.union (C := Cs)).symm ▸ hy
  simp only [mem_iUnion] at this
  obtain ⟨n, j, hj⟩ := this
  exact ⟨n, j, by rw [qmap_image_inl]; exact mem_image_of_mem _ hj⟩

lemma union_qmap : ⋃ (n : ℕ) (j : QCell Cs L n), qmap hQ n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun q => ?_
  simp only [mem_iUnion]
  rcases hQ.cover q with ⟨x, hxK, rfl⟩ | ⟨y, hy, rfl⟩
  · have : x ∈ ⋃ (n : ℕ) (j : cell K n), closedCell n j := (CWComplex.union (C := K)).symm ▸ hxK
    simp only [mem_iUnion] at this
    obtain ⟨n, j, hj⟩ := this
    by_cases hL : j ∈ L.I n
    · have hxL := L.closedCell_subset_of_mem hL hj
      obtain ⟨m, j', h⟩ := mem_C_cell hQ (hQ.mapsφ hxL)
      exact ⟨m, .inl j', by rw [hQ.glue x hxL]; exact h⟩
    · exact ⟨n, .inr ⟨j, hL⟩, by rw [qmap_image_inr]; exact mem_image_of_mem _ hj⟩
  · obtain ⟨m, j', h⟩ := mem_C_cell hQ hy
    exact ⟨m, .inl j', h⟩

/-! ### The CW structure -/

/-- **The CW structure on the adjunction space `Q = Cs ∪_φ K`.** Its `n`-cells are the `n`-cells
of `Cs` (followed by `πC`) and the `n`-cells of `K` outside `L` (followed by `πK`). -/
@[instance_reducible]
def cwComplex (hcell : IsCellularOn L φ Cs) : CWComplex (univ : Set Q) where
  cell := QCell Cs L
  map := qmap hQ
  source_eq n j := by rcases j with c | c <;> rfl
  continuousOn := continuousOn_qmap hQ
  continuousOn_symm := continuousOn_qmap_symm hQ
  pairwiseDisjoint' := pairwiseDisjoint_qmap hQ
  mapsTo' := mapsTo_qmap hQ hcell
  closed' S _ hS := closed_qmap hQ S hS
  union' := union_qmap hQ

section Cells

variable (hcell : IsCellularOn L φ Cs)

lemma cell_cwComplex (n : ℕ) :
    @RelCWComplex.cell Q _ univ ∅ (@CWComplex.instRelCWComplex Q _ univ (cwComplex hQ hcell)) n =
      QCell Cs L n := rfl

lemma closedCell_cwComplex_inl {n : ℕ} (c : cell Cs n) :
    @closedCell Q _ univ ∅ (@CWComplex.instRelCWComplex Q _ univ (cwComplex hQ hcell)) n
      (Sum.inl c) = πC '' closedCell n c :=
  qmap_image_inl hQ c _

lemma closedCell_cwComplex_inr {n : ℕ} (c : {c : cell K n // c ∉ L.I n}) :
    @closedCell Q _ univ ∅ (@CWComplex.instRelCWComplex Q _ univ (cwComplex hQ hcell)) n
      (Sum.inr c) = πK '' closedCell n c.1 :=
  qmap_image_inr hQ c _

/-- **Subcomplexes of the adjunction space**: for subcomplexes `K₁ ⊆ K`, `C₁ ⊆ Cs` with
`φ(K₁ ∩ L) ⊆ C₁`, the set `πK(K₁) ∪ πC(C₁)` is a subcomplex, spanned by the cells of `C₁` and the
cells of `K₁` outside `L`. -/
def imageSubcomplex [T2Space Q] (K₁ : Subcomplex K) (C₁ : Subcomplex Cs)
    (hK₁ : MapsTo φ ((K₁ : Set X) ∩ L) C₁) :
    @Subcomplex Q _ univ ∅ (@CWComplex.instRelCWComplex Q _ univ (cwComplex hQ hcell)) :=
  letI := cwComplex hQ hcell
  CWComplex.Subcomplex.mk' (univ : Set Q) (πK '' K₁ ∪ πC '' C₁)
    (fun n => {c | match c with
      | .inl c => c ∈ C₁.I n
      | .inr c => c.1 ∈ K₁.I n})
    (by
      rintro n ⟨c | c, hc⟩
      · refine (qmap_image_inl hQ c _).trans_subset ?_
        exact (image_mono (C₁.closedCell_subset_of_mem hc)).trans subset_union_right
      · refine (qmap_image_inr hQ c _).trans_subset ?_
        exact (image_mono (K₁.closedCell_subset_of_mem hc)).trans subset_union_left)
    (by
      apply Subset.antisymm
      · simp only [iUnion_subset_iff]
        rintro n ⟨c | c, hc⟩
        · refine (qmap_image_inl hQ c _).trans_subset ?_
          exact (image_mono (C₁.openCell_subset_of_mem hc)).trans subset_union_right
        · refine (qmap_image_inr hQ c _).trans_subset ?_
          exact (image_mono (K₁.openCell_subset_of_mem hc)).trans subset_union_left
      · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · obtain ⟨⟨m, j⟩, hj, hxj⟩ := (StableAdams.ArithmeticFractureSquare.CWCylinder.mem_subcomplex_iff K₁ x).1 hx
          simp only [mem_iUnion]
          by_cases hL : j ∈ L.I m
          · have hxL : x ∈ (L : Set X) := L.openCell_subset_of_mem hL hxj
            obtain ⟨⟨m', j'⟩, hj', hyj'⟩ := (StableAdams.ArithmeticFractureSquare.CWCylinder.mem_subcomplex_iff C₁ (φ x)).1
              (hK₁ ⟨hx, hxL⟩)
            refine ⟨m', ⟨.inl j', hj'⟩, ?_⟩
            show πK x ∈ qmap hQ m' (.inl j') '' ball 0 1
            rw [qmap_image_inl, hQ.glue x hxL]
            exact mem_image_of_mem _ hyj'
          · refine ⟨m, ⟨.inr ⟨j, hL⟩, hj⟩, ?_⟩
            show πK x ∈ qmap hQ m (.inr ⟨j, hL⟩) '' ball 0 1
            rw [qmap_image_inr]
            exact mem_image_of_mem _ hxj
        · obtain ⟨⟨m', j'⟩, hj', hyj'⟩ := (StableAdams.ArithmeticFractureSquare.CWCylinder.mem_subcomplex_iff C₁ y).1 hy
          simp only [mem_iUnion]
          refine ⟨m', ⟨.inl j', hj'⟩, ?_⟩
          show πC y ∈ qmap hQ m' (.inl j') '' ball 0 1
          rw [qmap_image_inl]
          exact mem_image_of_mem _ hyj')

lemma coe_imageSubcomplex [T2Space Q] (K₁ : Subcomplex K) (C₁ : Subcomplex Cs)
    (hK₁ : MapsTo φ ((K₁ : Set X) ∩ L) C₁) :
    letI := cwComplex hQ hcell
    (imageSubcomplex hQ hcell K₁ C₁ hK₁ : Set Q) = πK '' K₁ ∪ πC '' C₁ := rfl

end Cells

end StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.AdjCW
