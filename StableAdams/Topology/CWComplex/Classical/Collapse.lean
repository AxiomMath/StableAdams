module

public import StableAdams.Topology.Homotopy.Cube.BallSimplex
public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.CWComplex.Classical.Subcomplex

@[expose] public section

/-!
# Collapsing a CW subcomplex

Let `C` be a CW complex in a Hausdorff space `X` (Mathlib's classical `Topology.CWComplex C`)
and `E` a nonempty subcomplex. Let `π : C → Q` be *any* quotient map identifying exactly the points
of `E` (`IsCollapse E π`). Then `Q` carries a CW structure `cwComplex` on `univ` whose cells are

* in each dimension `n`, the cells of `C` not in `E` (`Sum.inl`), with characteristic maps the
  original characteristic maps followed by `π`;
* one new `0`-cell (`Sum.inr`, dimension `0` only), the image `pt` of `E`.

The restriction of `π` to the saturated open complement of `E` is a homeomorphism onto
`Q \ {pt}` (`isHomeomorph_restrict`).
-/

open Topology Set Metric

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  {Q : Type u} [TopologicalSpace Q]

/-- `π : C → Q` is the ordinary quotient of `C` collapsing precisely the subcomplex `E`. -/
structure IsCollapse (E : Subcomplex C) (π : C → Q) : Prop where
  isQuotientMap : IsQuotientMap π
  eq_iff : ∀ a b : C, π a = π b ↔ a = b ∨ ((a : X) ∈ (E : Set X) ∧ (b : X) ∈ (E : Set X))

variable {E : Subcomplex C} {π : C → Q}

namespace IsCollapse

variable (hπ : IsCollapse E π)
include hπ

lemma eq_of_notMem {a b : C} (ha : (a : X) ∉ (E : Set X)) (h : π a = π b) : a = b :=
  ((hπ.eq_iff a b).1 h).resolve_right fun h' => ha h'.1

lemma eq_of_mem {a b : C} (ha : (a : X) ∈ (E : Set X)) (hb : (b : X) ∈ (E : Set X)) :
    π a = π b :=
  (hπ.eq_iff a b).2 (Or.inr ⟨ha, hb⟩)

lemma continuous : Continuous π := hπ.isQuotientMap.continuous

lemma surjective : Function.Surjective π := hπ.isQuotientMap.surjective

end IsCollapse

/-! ### The collapsed point -/

/-- A point of `C` in `E`. -/
def ePt (hE : (E : Set X).Nonempty) : C := ⟨hE.some, E.subset_complex hE.some_mem⟩

/-- The new `0`-cell, the image of `E`. -/
def pt (π : C → Q) (hE : (E : Set X).Nonempty) : Q := π (ePt hE)

lemma map_eq_pt (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {a : C}
    (ha : (a : X) ∈ (E : Set X)) : π a = pt π hE :=
  hπ.eq_of_mem ha hE.some_mem

lemma map_ne_pt (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {a : C}
    (ha : (a : X) ∉ (E : Set X)) : π a ≠ pt π hE := fun h =>
  ha ((congrArg Subtype.val (hπ.eq_of_notMem ha h)) ▸ hE.some_mem)

/-! ### The complement of the collapsed point -/

/-- The complement of `E` in `C`. -/
def compl (E : Subcomplex C) : Set C := {a | (a : X) ∉ (E : Set X)}

lemma isOpen_compl : IsOpen (compl E) :=
  (E.closed.preimage continuous_subtype_val).isOpen_compl

lemma preimage_image_compl (hπ : IsCollapse E π) : π ⁻¹' (π '' compl E) = compl E := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro a ⟨b, hb, he⟩
  rw [hπ.eq_of_notMem hb he] at hb
  exact hb

lemma isOpen_image_compl (hπ : IsCollapse E π) : IsOpen (π '' compl E) := by
  rw [← hπ.isQuotientMap.isOpen_preimage, preimage_image_compl hπ]
  exact isOpen_compl

/-- **`π` restricted to the saturated open complement of `E` is a homeomorphism onto its image
`Q \ {pt}`.** -/
theorem isHomeomorph_restrict (hπ : IsCollapse E π) :
    IsHomeomorph ((π '' compl E).restrictPreimage π) := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨hπ.isQuotientMap.restrictPreimage_isOpen (isOpen_image_compl hπ), ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have ha' : a ∈ compl E := preimage_image_compl hπ ▸ ha
  exact Subtype.ext (hπ.eq_of_notMem ha' (congrArg Subtype.val h))

/-! ### Characteristic maps of the old cells -/

lemma map_mem_complex {n : ℕ} (c : cell C n) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    map n c x ∈ C :=
  closedCell_subset_complex n c (mem_image_of_mem _ hx)

variable (π) in
/-- The old characteristic map followed by `π` (precomposed with the retraction of `ℝⁿ` onto the
closed unit cube). -/
def chi {n : ℕ} (c : cell C n) (x : Fin n → ℝ) : Q :=
  π ⟨map n c (RealizationCW.clamp n x), map_mem_complex c (RealizationCW.clamp n x).2⟩

lemma chi_of_mem {n : ℕ} (c : cell C n) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    chi π c x = π ⟨map n c x, map_mem_complex c hx⟩ := by
  unfold chi
  congr 3
  rw [RealizationCW.clamp_of_mem n hx]

lemma continuous_chi (hπ : IsCollapse E π) {n : ℕ} (c : cell C n) : Continuous (chi π c) :=
  hπ.continuous.comp (Continuous.subtype_mk ((RelCWComplex.continuousOn n c).comp_continuous
    (continuous_subtype_val.comp (RealizationCW.continuous_clamp n)) fun x =>
      (RealizationCW.clamp n x).2) _)

lemma chi_image_closedBall {n : ℕ} (c : cell C n) :
    chi π c '' closedBall 0 1 = π '' (Subtype.val ⁻¹' closedCell n c) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, (chi_of_mem c hx).symm⟩
  · rintro ⟨⟨p, hp⟩, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, chi_of_mem c hx⟩

lemma chi_image_ball {n : ℕ} (c : cell C n) :
    chi π c '' ball 0 1 = π '' (Subtype.val ⁻¹' openCell n c) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, (chi_of_mem c (ball_subset_closedBall hx)).symm⟩
  · rintro ⟨⟨p, hp⟩, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, chi_of_mem c (ball_subset_closedBall hx)⟩

lemma map_notMem {n : ℕ} {c : cell C n} (hc : c ∉ E.I n) {x : Fin n → ℝ} (hx : x ∈ ball 0 1) :
    map n c x ∉ (E : Set X) := fun h =>
  (E.disjoint_openCell_subcomplex_of_not_mem hc).notMem_of_mem_left (mem_image_of_mem _ hx) h

lemma injOn_chi (hπ : IsCollapse E π) {n : ℕ} {c : cell C n} (hc : c ∉ E.I n) :
    InjOn (chi π c) (ball 0 1) := by
  intro x hx x' hx' h
  rw [chi_of_mem c (ball_subset_closedBall hx), chi_of_mem c (ball_subset_closedBall hx')] at h
  have := congrArg Subtype.val (hπ.eq_of_notMem (map_notMem hc hx) h)
  have hs := (RelCWComplex.source_eq n c).symm
  exact (map n c).injOn (hs ▸ hx) (hs ▸ hx') this

open Classical in
/-- The characteristic map of an old cell outside `E`. -/
def mapOld (hπ : IsCollapse E π) {n : ℕ} (c : cell C n) (hc : c ∉ E.I n) :
    PartialEquiv (Fin n → ℝ) Q where
  toFun := chi π c
  invFun z := if h : ∃ x ∈ ball (0 : Fin n → ℝ) 1, chi π c x = z then h.choose else 0
  source := ball 0 1
  target := chi π c '' ball 0 1
  map_source' x hx := mem_image_of_mem _ hx
  map_target' z hz := by
    have hz' : ∃ x ∈ ball (0 : Fin n → ℝ) 1, chi π c x = z := hz
    rw [dite_eq_left hz']
    exact hz'.choose_spec.1
  left_inv' x hx := by
    have h : ∃ x' ∈ ball (0 : Fin n → ℝ) 1, chi π c x' = chi π c x := ⟨x, hx, rfl⟩
    rw [dite_eq_left h]
    exact injOn_chi hπ hc h.choose_spec.1 hx h.choose_spec.2
  right_inv' z hz := by
    have hz' : ∃ x ∈ ball (0 : Fin n → ℝ) 1, chi π c x = z := hz
    rw [dite_eq_left hz']
    exact hz'.choose_spec.2

lemma mapOld_apply (hπ : IsCollapse E π) {n : ℕ} (c : cell C n) (hc : c ∉ E.I n) :
    ⇑(mapOld hπ c hc) = chi π c := rfl

lemma continuousOn_mapOld_symm (hπ : IsCollapse E π) {n : ℕ} (c : cell C n) (hc : c ∉ E.I n) :
    ContinuousOn (mapOld hπ c hc).symm (mapOld hπ c hc).target := by
  set W := π '' compl E
  let s := (isHomeomorph_restrict hπ).homeomorph.symm
  have hs : ∀ w : W, π (s w).1 = w.1 := fun w =>
    congrArg Subtype.val ((isHomeomorph_restrict hπ).homeomorph.apply_symm_apply w)
  have hchiW : ∀ x ∈ ball (0 : Fin n → ℝ) 1, chi π c x ∈ W := by
    intro x hx
    rw [chi_of_mem c (ball_subset_closedBall hx)]
    exact mem_image_of_mem _ (map_notMem hc hx)
  have hTW : ∀ z ∈ (mapOld hπ c hc).target, z ∈ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hchiW x hx
  have hval : ∀ x (hx : x ∈ ball (0 : Fin n → ℝ) 1),
      ((s ⟨chi π c x, hchiW x hx⟩).1 : X) = map n c x := by
    intro x hx
    have h1 : π (s ⟨chi π c x, hchiW x hx⟩).1 = chi π c x := hs _
    have h2 := h1.trans (chi_of_mem c (ball_subset_closedBall hx))
    exact (congrArg Subtype.val (hπ.eq_of_notMem (map_notMem hc hx) h2.symm)).symm
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (mapOld hπ c hc).target.domRestrict (mapOld hπ c hc).symm =
      fun z => (map n c).symm (s ⟨z.1, hTW _ z.2⟩).1.1 := by
    funext ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := hz
    show (mapOld hπ c hc).symm (chi π c x) = (map n c).symm ((s ⟨chi π c x, hchiW x hx⟩).1 : X)
    rw [hval x hx]
    exact ((mapOld hπ c hc).left_inv hx).trans
      ((map n c).left_inv ((RelCWComplex.source_eq n c).symm ▸ hx)).symm
  rw [heq]
  refine (RelCWComplex.continuousOn_symm n c).comp_continuous ?_ ?_
  · exact continuous_subtype_val.comp (continuous_subtype_val.comp (s.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val) _)))
  · rintro ⟨_, x, hx, rfl⟩
    change ((s ⟨chi π c x, hchiW x hx⟩).1 : X) ∈ (map n c).target
    rw [hval x hx]
    exact (map n c).map_source ((RelCWComplex.source_eq n c).symm ▸ hx)

/-! ### The characteristic map of the new zero-cell -/

/-- The constant characteristic map of the new `0`-cell. -/
def mapNew (q : Q) (n : ℕ) (h : n = 0) : PartialEquiv (Fin n → ℝ) Q where
  toFun _ := q
  invFun _ := 0
  source := ball 0 1
  target := {q}
  map_source' _ _ := rfl
  map_target' _ _ := by
    subst h
    simp
  left_inv' x _ := by
    subst h
    exact Subsingleton.elim _ _
  right_inv' _ hz := hz.symm

lemma mapNew_image {q : Q} {n : ℕ} (h : n = 0) {s : Set (Fin n → ℝ)} (hs : s.Nonempty) :
    mapNew q n h '' s = {q} :=
  hs.image_const q

lemma ball_nonempty (n : ℕ) : (ball (0 : Fin n → ℝ) 1).Nonempty :=
  ⟨0, mem_ball_self one_pos⟩

lemma sphere_zero_eq_empty : sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
  exact zero_ne_one hx

/-! ### The CW structure on the collapse -/

variable (E) in
/-- The cells of the collapse: the old cells outside `E`, and one new `0`-cell. -/
abbrev QCell (n : ℕ) : Type u := {c : cell C n // c ∉ E.I n} ⊕ ULift.{u} (PLift (n = 0))

/-- The characteristic maps of the collapse. -/
def qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) (n : ℕ) :
    QCell E n → PartialEquiv (Fin n → ℝ) Q
  | .inl c => mapOld hπ c.1 c.2
  | .inr h => mapNew (pt π hE) n h.down.down

lemma qmap_inl (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {n : ℕ}
    (c : {c : cell C n // c ∉ E.I n}) : qmap hπ hE n (.inl c) = mapOld hπ c.1 c.2 := rfl

lemma qmap_inr (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {n : ℕ}
    (h : ULift.{u} (PLift (n = 0))) : qmap hπ hE n (.inr h) = mapNew (pt π hE) n h.down.down :=
  rfl

lemma qmap_image_closedBall_inl (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {n : ℕ}
    (c : {c : cell C n // c ∉ E.I n}) :
    qmap hπ hE n (.inl c) '' closedBall 0 1 = π '' (Subtype.val ⁻¹' closedCell n c.1) :=
  chi_image_closedBall c.1

lemma qmap_image_ball_inl (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {n : ℕ}
    (c : {c : cell C n // c ∉ E.I n}) :
    qmap hπ hE n (.inl c) '' ball 0 1 = π '' (Subtype.val ⁻¹' openCell n c.1) :=
  chi_image_ball c.1

lemma qmap_image_inr (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) {n : ℕ}
    (h : ULift.{u} (PLift (n = 0))) {s : Set (Fin n → ℝ)} (hs : s.Nonempty) :
    qmap hπ hE n (.inr h) '' s = {pt π hE} :=
  mapNew_image h.down.down hs

lemma pairwiseDisjoint_qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) :
    (univ : Set (Σ n, QCell E n)).PairwiseDisjoint
      (fun ni => qmap hπ hE ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, c | h⟩ - ⟨m, c' | h'⟩ - hne
  · simp only [Function.onFun]
    rw [qmap_image_ball_inl, qmap_image_ball_inl, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    have hpE : (p : X) ∉ (E : Set X) := fun h =>
      (E.disjoint_openCell_subcomplex_of_not_mem c.2).notMem_of_mem_left hp h
    have := hπ.eq_of_notMem hpE he.symm
    subst this
    have hσ := eq_of_not_disjoint_openCell (C := C) (n := n) (j := c.1) (m := m) (i := c'.1)
      (Set.not_disjoint_iff.2 ⟨_, hp, hp'⟩)
    obtain ⟨c, hc⟩ := c
    obtain ⟨c', hc'⟩ := c'
    simp only [Sigma.mk.inj_iff] at hσ
    obtain ⟨rfl, hσ⟩ := hσ
    obtain rfl := eq_of_heq hσ
    exact hne rfl
  · simp only [Function.onFun]
    rw [qmap_image_ball_inl, qmap_image_inr _ _ _ (ball_nonempty m), Set.disjoint_singleton_right]
    rintro ⟨p, hp, he⟩
    have hpE : (p : X) ∉ (E : Set X) := fun h =>
      (E.disjoint_openCell_subcomplex_of_not_mem c.2).notMem_of_mem_left hp h
    exact map_ne_pt hπ hE hpE he
  · simp only [Function.onFun]
    rw [qmap_image_ball_inl, qmap_image_inr _ _ _ (ball_nonempty n), Set.disjoint_singleton_left]
    rintro ⟨p, hp, he⟩
    have hpE : (p : X) ∉ (E : Set X) := fun h =>
      (E.disjoint_openCell_subcomplex_of_not_mem c'.2).notMem_of_mem_left hp h
    exact map_ne_pt hπ hE hpE he
  · obtain ⟨⟨hn⟩⟩ := h
    obtain ⟨⟨hm⟩⟩ := h'
    subst hn hm
    exact absurd rfl hne

open Classical in
/-- The finite sets of collapse cells covering the frontier of an old cell. -/
def frontierCells (I : Π m, Finset (cell C m)) (m : ℕ) : Finset (QCell E m) :=
  ((I m).subtype (· ∉ E.I m)).disjSum (if h : m = 0 then {⟨⟨h⟩⟩} else ∅)

open Classical in
lemma inr_mem_frontierCells (I : Π m, Finset (cell C m)) :
    (Sum.inr ⟨⟨rfl⟩⟩ : QCell E 0) ∈ frontierCells (E := E) I 0 := by
  unfold frontierCells
  rw [Finset.inr_mem_disjSum, dite_eq_left rfl]
  exact Finset.mem_singleton_self _

open Classical in
lemma inl_mem_frontierCells (I : Π m, Finset (cell C m)) {m : ℕ} {j : cell C m} (hj : j ∈ I m)
    (hjE : j ∉ E.I m) : (Sum.inl ⟨j, hjE⟩ : QCell E m) ∈ frontierCells (E := E) I m := by
  unfold frontierCells
  rw [Finset.inl_mem_disjSum]
  exact Finset.mem_subtype.2 hj

lemma mapsTo_qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) (n : ℕ) (c : QCell E n) :
    ∃ I : Π m, Finset (QCell E m), MapsTo (qmap hπ hE n c) (sphere 0 1)
      (⋃ (m < n) (j ∈ I m), qmap hπ hE m j '' closedBall 0 1) := by
  classical
  rcases c with c | h
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo n c.1
    refine ⟨frontierCells I, fun x hx => ?_⟩
    have hx' := sphere_subset_closedBall hx
    have := hI hx
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨m, hm, j, hj, y, hy, hyx⟩ := this
    have hq : qmap hπ hE n (.inl c) x = π ⟨map n c.1 x, map_mem_complex c.1 hx'⟩ :=
      chi_of_mem c.1 hx'
    rw [hq]
    by_cases hjE : j ∈ E.I m
    · refine ⟨0, lt_of_le_of_lt (Nat.zero_le m) hm, Sum.inr ⟨⟨rfl⟩⟩, ?_, ?_⟩
      · exact inr_mem_frontierCells I
      · rw [qmap_image_inr _ _ _ (nonempty_closedBall.2 zero_le_one)]
        refine map_eq_pt hπ hE ?_
        exact E.closedCell_subset_of_mem hjE ⟨y, hy, hyx⟩
    · refine ⟨m, hm, Sum.inl ⟨j, hjE⟩, ?_, ?_⟩
      · exact inl_mem_frontierCells I hj hjE
      · rw [qmap_image_closedBall_inl]
        exact ⟨⟨_, map_mem_complex c.1 hx'⟩, ⟨y, hy, hyx⟩, rfl⟩
  · obtain ⟨⟨hn⟩⟩ := h
    subst hn
    refine ⟨fun _ => ∅, ?_⟩
    rw [sphere_zero_eq_empty]
    exact mapsTo_empty _ _

lemma isCompact_closedBall' (n : ℕ) : IsCompact (closedBall (0 : Fin n → ℝ) 1) :=
  isCompact_closedBall 0 1

lemma closed_qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) (A : Set Q)
    (hA : ∀ n j, IsClosed (A ∩ qmap hπ hE n j '' closedBall 0 1)) : IsClosed A := by
  rw [← hπ.isQuotientMap.isClosed_preimage]
  set S : Set X := Subtype.val '' (π ⁻¹' A)
  have hSC : S ⊆ C := by
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  have hS : IsClosed S := by
    refine (CWComplex.closed C S hSC).2 fun n j => ?_
    by_cases hj : j ∈ E.I n
    · by_cases hpt : pt π hE ∈ A
      · have : S ∩ closedCell n j = closedCell n j := by
          refine inter_eq_right.2 fun p hp => ?_
          have hpE := E.closedCell_subset_of_mem hj hp
          refine ⟨⟨p, E.subset_complex hpE⟩, ?_, rfl⟩
          change π _ ∈ A
          rw [map_eq_pt hπ hE hpE]
          exact hpt
        rw [this]
        exact isClosed_closedCell
      · have : S ∩ closedCell n j = ∅ := by
          refine eq_empty_of_forall_notMem fun p ⟨⟨a, ha, hap⟩, hp⟩ => ?_
          subst hap
          have hpE := E.closedCell_subset_of_mem hj hp
          change π a ∈ A at ha
          rw [map_eq_pt hπ hE hpE] at ha
          exact hpt ha
        rw [this]
        exact isClosed_empty
    · have hcl := hA n (Sum.inl ⟨j, hj⟩)
      let K : Set (Fin n → ℝ) := closedBall 0 1 ∩ chi π j ⁻¹' A
      have hK : IsCompact K := by
        have : K = closedBall 0 1 ∩ chi π j ⁻¹' (A ∩ qmap hπ hE n (.inl ⟨j, hj⟩) '' closedBall 0 1)
            := by
          ext x
          simp only [K, mem_inter_iff, mem_preimage]
          exact ⟨fun h => ⟨h.1, h.2, mem_image_of_mem _ h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
        rw [this]
        exact (isCompact_closedBall' n).inter_right (hcl.preimage (continuous_chi hπ j))
      have : S ∩ closedCell n j = map n j '' K := by
        ext p
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, x, hx, hxp⟩
          refine ⟨x, ⟨hx, ?_⟩, hxp⟩
          change chi π j x ∈ A
          rw [chi_of_mem j hx]
          have : (⟨map n j x, map_mem_complex j hx⟩ : C) = a := Subtype.ext hxp
          rw [this]
          exact ha
        · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
          refine ⟨⟨⟨_, map_mem_complex j hx⟩, ?_, rfl⟩, x, hx, rfl⟩
          change π _ ∈ A
          rw [← chi_of_mem (π := π) j hx]
          exact hxA
      rw [this]
      exact (hK.image_of_continuousOn ((RelCWComplex.continuousOn n j).mono
        inter_subset_left)).isClosed
  have : π ⁻¹' A = Subtype.val ⁻¹' S := by
    rw [preimage_image_eq _ Subtype.val_injective]
  rw [this]
  exact hS.preimage continuous_subtype_val

lemma union_qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) :
    ⋃ (n : ℕ) (j : QCell E n), qmap hπ hE n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨⟨p, hpC⟩, rfl⟩ := hπ.surjective z
  have : p ∈ ⋃ (n : ℕ) (j : cell C n), closedCell n j := (CWComplex.union (C := C)).symm ▸ hpC
  simp only [mem_iUnion] at this ⊢
  obtain ⟨n, j, hp⟩ := this
  by_cases hj : j ∈ E.I n
  · refine ⟨0, Sum.inr ⟨⟨rfl⟩⟩, ?_⟩
    rw [qmap_image_inr _ _ _ (nonempty_closedBall.2 zero_le_one)]
    exact map_eq_pt hπ hE (E.closedCell_subset_of_mem hj hp)
  · refine ⟨n, Sum.inl ⟨j, hj⟩, ?_⟩
    rw [qmap_image_closedBall_inl]
    exact ⟨⟨p, hpC⟩, hp, rfl⟩

lemma continuousOn_qmap (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) (n : ℕ)
    (j : QCell E n) : ContinuousOn (qmap hπ hE n j) (closedBall 0 1) := by
  rcases j with c | h
  · exact (continuous_chi hπ c.1).continuousOn
  · exact continuousOn_const

lemma continuousOn_qmap_symm (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) (n : ℕ)
    (j : QCell E n) : ContinuousOn (qmap hπ hE n j).symm (qmap hπ hE n j).target := by
  rcases j with c | h
  · exact continuousOn_mapOld_symm hπ c.1 c.2
  · exact continuousOn_const

/-- **The CW structure on the collapse `C/E`.** Its `n`-cells are the cells of `C` outside `E`,
together with one new `0`-cell, the collapsed point. -/
@[instance_reducible]
def cwComplex (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty) : CWComplex (univ : Set Q) where
  cell := QCell E
  map := qmap hπ hE
  source_eq n j := by rcases j with c | h <;> rfl
  continuousOn := continuousOn_qmap hπ hE
  continuousOn_symm := continuousOn_qmap_symm hπ hE
  pairwiseDisjoint' := pairwiseDisjoint_qmap hπ hE
  mapsTo' := mapsTo_qmap hπ hE
  closed' A _ hA := closed_qmap hπ hE A hA
  union' := union_qmap hπ hE

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse
