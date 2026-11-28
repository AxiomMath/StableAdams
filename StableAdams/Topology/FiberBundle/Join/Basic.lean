module

public import Mathlib.Analysis.Convex.StdSimplex
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace

@[expose] public section

/-!
# The finite-indexed topological join `J_I(G)`: definition and point set

For `S ⊆ ℕ`, a *representative* is a nonempty finite `F ⊆ S` with a point of the coefficient-simplex
piece `G^F × Δ^F` (ordinary product of `F → G` with `stdSimplex ℝ F`). `Join S G` is the ordinary
quotient of the coproduct `∐_{∅ ≠ F ⊆ S} G^F × Δ^F` by the relation `Del` *deleting zero-weight
coordinates and their labels*. For a finite index set `I`, `J I G = Join ↑I G` is
`J_I(G)`; `J ∅ G` is empty.

Main results here:
* `mk_eq_mk_iff`: two representatives are identified iff they have the same extended weights
  `ℕ → ℝ` and the same labels at every positive weight;
* `isQuotientMap_mk`, `continuous_iff_pieces`: maps out of the join are tested on the
  coefficient-simplex pieces;
* `t2Space_join` (any Hausdorff `G`) and `isGeneratedBy_join` (Hausdorff locally compact `G`, of
  arbitrary cardinality).
-/

open Set Topology unitInterval StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Classical

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TopJoin

/-- The index set `{F ⊆ S | F finite, F ≠ ∅}` of the coproduct. -/
def Idx (S : Set ℕ) : Type := {F : Finset ℕ // F.Nonempty ∧ (↑F : Set ℕ) ⊆ S}

/-- The coefficient-simplex piece `G^F × Δ^F` (ordinary product topology). -/
abbrev Piece (G : Type u) (F : Finset ℕ) : Type u := (F → G) × stdSimplex ℝ F

/-- The coproduct `∐_{∅ ≠ F ⊆ S} G^F × Δ^F` of the pieces. -/
abbrev Rep (S : Set ℕ) (G : Type u) : Type u := Σ F : Idx S, Piece G F.1

variable {S S' : Set ℕ} {G : Type u}

/-- The weights of a representative, extended by zero to all of `ℕ`. -/
def wt (p : Rep S G) (i : ℕ) : ℝ := if h : i ∈ p.1.1 then p.2.2.1 ⟨i, h⟩ else 0

theorem wt_of_mem (p : Rep S G) {i : ℕ} (h : i ∈ p.1.1) : wt p i = p.2.2.1 ⟨i, h⟩ := dite_eq_left h

theorem wt_of_notMem (p : Rep S G) {i : ℕ} (h : i ∉ p.1.1) : wt p i = 0 := dite_eq_right h

theorem wt_nonneg (p : Rep S G) (i : ℕ) : 0 ≤ wt p i := by
  unfold wt; split_ifs
  · exact p.2.2.2.1 _
  · exact le_rfl

theorem sum_wt (p : Rep S G) : ∑ i ∈ p.1.1, wt p i = 1 := by
  rw [← Finset.sum_coe_sort]
  rw [← p.2.2.2.2]
  exact Finset.sum_congr rfl fun i _ => wt_of_mem p i.2

theorem mem_of_wt_ne_zero (p : Rep S G) {i : ℕ} (h : wt p i ≠ 0) : i ∈ p.1.1 := by
  by_contra h'; exact h (wt_of_notMem p h')

theorem mem_of_wt_pos (p : Rep S G) {i : ℕ} (h : 0 < wt p i) : i ∈ p.1.1 :=
  mem_of_wt_ne_zero p h.ne'

/-- **Deletion of zero-weight coordinates and their labels.** `Del p q`: `q` is obtained from `p`
by deleting some coordinates of weight zero together with their labels. -/
def Del (p q : Rep S G) : Prop :=
  ∃ hsub : q.1.1 ⊆ p.1.1, (∀ i (hi : i ∈ p.1.1), i ∉ q.1.1 → p.2.2.1 ⟨i, hi⟩ = 0) ∧
    ∀ i (hi : i ∈ q.1.1), q.2.2.1 ⟨i, hi⟩ = p.2.2.1 ⟨i, hsub hi⟩ ∧
      q.2.1 ⟨i, hi⟩ = p.2.1 ⟨i, hsub hi⟩

variable (S G) in
/-- **The join.** The ordinary quotient of `∐_{∅ ≠ F ⊆ S} G^F × Δ^F` by deleting zero-weight
coordinates and their labels. -/
def Join : Type u := Quot (@Del S G)

/-- `J_Λ(G)` for a finite index set `Λ ⊂ ℕ` (the record's `J_I(G)`). -/
abbrev J (Λ : Finset ℕ) (G : Type u) : Type u := Join (↑Λ : Set ℕ) G

/-- `J_N(G) = J_{{0,…,N}}(G)`. -/
abbrev JN (N : ℕ) (G : Type u) : Type u := J (Finset.range (N + 1)) G

/-- The quotient map `∐ G^F × Δ^F → Join S G`. -/
def mk : Rep S G → Join S G := Quot.mk _

theorem mk_surjective : Function.Surjective (mk : Rep S G → Join S G) := Quot.exists_rep

section Topology

variable [TopologicalSpace G]

instance : TopologicalSpace (Join S G) := inferInstanceAs (TopologicalSpace (Quot _))

theorem isQuotientMap_mk : IsQuotientMap (mk : Rep S G → Join S G) := isQuotientMap_quot_mk

theorem continuous_mk : Continuous (mk : Rep S G → Join S G) := isQuotientMap_mk.continuous

theorem continuous_mk_piece (F : Idx S) :
    Continuous fun x : Piece G F.1 => mk (⟨F, x⟩ : Rep S G) :=
  continuous_mk.comp continuous_sigmaMk

end Topology

/-! ### The identification relation -/

/-- Equal labels at every positive weight. -/
def LabEq (p q : Rep S G) : Prop :=
  ∀ i (hp : i ∈ p.1.1) (hq : i ∈ q.1.1), 0 < wt p i → p.2.1 ⟨i, hp⟩ = q.2.1 ⟨i, hq⟩

/-- Same extended weights and same labels at positive weights. -/
def Rel (p q : Rep S G) : Prop := wt p = wt q ∧ LabEq p q

theorem Rel.refl (p : Rep S G) : Rel p p := ⟨rfl, fun _ _ _ _ => rfl⟩

theorem Rel.symm {p q : Rep S G} (h : Rel p q) : Rel q p :=
  ⟨h.1.symm, fun i hq hp hw => (h.2 i hp hq (by rwa [h.1])).symm⟩

theorem Rel.trans {p q r : Rep S G} (h₁ : Rel p q) (h₂ : Rel q r) : Rel p r := by
  refine ⟨h₁.1.trans h₂.1, fun i hp hr hw => ?_⟩
  have hwq : 0 < wt q i := by rwa [← h₁.1]
  exact (h₁.2 i hp (mem_of_wt_pos q hwq) hw).trans (h₂.2 i _ hr hwq)

theorem Del.rel {p q : Rep S G} (h : Del p q) : Rel p q := by
  obtain ⟨hsub, hz, hv⟩ := h
  refine ⟨funext fun i => ?_, fun i hp hq _ => (hv i hq).2.symm⟩
  by_cases hq : i ∈ q.1.1
  · rw [wt_of_mem p (hsub hq), wt_of_mem q hq, (hv i hq).1]
  · rw [wt_of_notMem q hq]
    by_cases hp : i ∈ p.1.1
    · rw [wt_of_mem p hp, hz i hp hq]
    · exact wt_of_notMem p hp

theorem rel_of_mk_eq {p q : Rep S G} (h : mk p = mk q) : Rel p q := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.rel
  | refl => exact Rel.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Restriction to a sub-support and change of index set -/

/-- The same representative, regarded over a larger index set. -/
def inclRep (h : S ⊆ S') (p : Rep S G) : Rep S' G := ⟨⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, p.2⟩

@[simp] theorem wt_inclRep (h : S ⊆ S') (p : Rep S G) : wt (inclRep h p) = wt p := rfl

/-- Restriction of `p` to a sub-support `K ⊆ supp p` outside of which all weights vanish. -/
def restrict (p : Rep S' G) (K : Finset ℕ) (hK : K ⊆ p.1.1) (hne : K.Nonempty)
    (hKS : (↑K : Set ℕ) ⊆ S) (hz : ∀ i ∈ p.1.1, i ∉ K → wt p i = 0) : Rep S G :=
  ⟨⟨K, hne, hKS⟩, (fun i => p.2.1 ⟨i, hK i.2⟩, ⟨fun i => wt p i, fun i => wt_nonneg p i, by
    rw [Finset.sum_coe_sort (f := wt p), Finset.sum_subset hK hz, sum_wt]⟩)⟩

theorem del_restrict (h : S ⊆ S') (p : Rep S' G) (K : Finset ℕ) (hK : K ⊆ p.1.1)
    (hne : K.Nonempty) (hKS : (↑K : Set ℕ) ⊆ S) (hz : ∀ i ∈ p.1.1, i ∉ K → wt p i = 0) :
    Del p (inclRep h (restrict p K hK hne hKS hz)) :=
  ⟨hK, fun i hi hiK => by rw [← wt_of_mem p hi]; exact hz i hi hiK,
    fun i hi => ⟨wt_of_mem p (hK hi), rfl⟩⟩

theorem suppRep_nonempty (p : Rep S G) : (p.1.1.filter fun i => 0 < wt p i).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h1 := sum_wt p
  rw [← Finset.sum_filter_add_sum_filter_not p.1.1 (fun i => 0 < wt p i), hne,
    Finset.sum_empty, zero_add, Finset.sum_eq_zero fun i hi => ?_] at h1
  · exact zero_ne_one h1
  · exact le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (wt_nonneg p i)

theorem suppRep_zero (p : Rep S G) :
    ∀ i ∈ p.1.1, i ∉ (p.1.1.filter fun i => 0 < wt p i) → wt p i = 0 := fun i _ hi =>
  le_antisymm (by
    by_contra h'; exact hi (Finset.mem_filter.2 ⟨mem_of_wt_pos p (not_le.1 h'), not_le.1 h'⟩))
    (wt_nonneg p i)

/-- The support (positive-weight) representative. -/
def suppRep (p : Rep S G) : Rep S G :=
  restrict p (p.1.1.filter fun i => 0 < wt p i) (Finset.filter_subset _ _) (suppRep_nonempty p)
    (fun _ hi => p.1.2.2 (Finset.filter_subset _ _ hi)) (suppRep_zero p)

theorem mk_eq_mk_suppRep (p : Rep S G) : mk p = mk (suppRep p) :=
  Quot.sound (del_restrict subset_rfl p _ (Finset.filter_subset _ _) (suppRep_nonempty p)
    (fun _ hi => p.1.2.2 (Finset.filter_subset _ _ hi)) (suppRep_zero p))

/-- **Identification criterion.** Two representatives define the same point of the join iff they
have the same extended weights and the same labels at all positive weights. -/
theorem mk_eq_mk_iff {p q : Rep S G} : mk p = mk q ↔ Rel p q := by
  refine ⟨rel_of_mk_eq, fun h => ?_⟩
  rw [mk_eq_mk_suppRep p]
  symm
  refine Quot.sound ⟨fun i hi => ?_, fun i hi hiK => ?_, fun i hi => ?_⟩
  · have hpos := (Finset.mem_filter.1 hi).2
    exact mem_of_wt_pos q (by rwa [← h.1])
  · rw [← wt_of_mem q hi, ← h.1]
    refine le_antisymm ?_ (wt_nonneg p i)
    by_contra h'
    exact hiK (Finset.mem_filter.2 ⟨mem_of_wt_pos p (not_le.1 h'), not_le.1 h'⟩)
  · have hpos := (Finset.mem_filter.1 hi).2
    refine ⟨?_, h.2 i _ _ hpos⟩
    exact (congrFun h.1 i).trans (wt_of_mem q _)

/-! ### Weights on the join -/

/-- The extended weights of a point of the join. -/
def wtJ : Join S G → ℕ → ℝ := Quot.lift wt fun _ _ h => h.rel.1

@[simp] theorem wtJ_mk (p : Rep S G) : wtJ (mk p) = wt p := rfl

section Topology

variable [TopologicalSpace G]

theorem continuous_wt (i : ℕ) : Continuous fun p : Rep S G => wt p i := by
  refine continuous_sigma fun F => ?_
  by_cases h : i ∈ F.1
  · simp only [wt, h, dite_true]
    exact (continuous_apply (⟨i, h⟩ : (F.1 : Finset ℕ))).comp (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : Piece G F.1 → _)))
  · simp only [wt, h, dite_false]
    exact continuous_const

theorem continuous_wtJ (i : ℕ) : Continuous fun z : Join S G => wtJ z i :=
  isQuotientMap_mk.continuous_iff.2 (continuous_wt i)

end Topology

/-! ### Maps out of the join are tested on the pieces -/

variable [TopologicalSpace G]

theorem continuous_sigma_prod {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : (Σ i, X i) × Y → Z}
    (h : ∀ i, Continuous fun p : X i × Y => f (⟨i, p.1⟩, p.2)) : Continuous f := by
  have : f = (fun q : Σ i, X i × Y => f (⟨q.1, q.2.1⟩, q.2.2)) ∘ Homeomorph.sigmaProdDistrib := by
    funext ⟨⟨i, x⟩, y⟩; rfl
  rw [this]
  exact (continuous_sigma h).comp (Homeomorph.continuous _)

/-- Maps out of the join are tested on the coefficient-simplex pieces. -/
theorem continuous_iff_pieces {Z : Type*} [TopologicalSpace Z] {f : Join S G → Z} :
    Continuous f ↔ ∀ F : Idx S, Continuous fun x : Piece G F.1 => f (mk ⟨F, x⟩) :=
  ⟨fun hf F => hf.comp (continuous_mk_piece F), fun h =>
    isQuotientMap_mk.continuous_iff.2 (continuous_sigma h)⟩

theorem isOpen_iff_pieces {U : Set (Join S G)} :
    IsOpen U ↔ ∀ F : Idx S, IsOpen {x : Piece G F.1 | mk ⟨F, x⟩ ∈ U} := by
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_sigma_iff]; rfl

/-! ### Hausdorff -/

/-- Points with positive weight at `i` and label at `i` in `U`. -/
def labSet (i : ℕ) (U : Set G) : Set (Join S G) :=
  {z | ∃ p, mk p = z ∧ ∃ h : i ∈ p.1.1, 0 < wt p i ∧ p.2.1 ⟨i, h⟩ ∈ U}

omit [TopologicalSpace G] in
theorem mk_mem_labSet_iff (i : ℕ) (U : Set G) (q : Rep S G) :
    mk q ∈ labSet i U ↔ ∃ h : i ∈ q.1.1, 0 < wt q i ∧ q.2.1 ⟨i, h⟩ ∈ U := by
  constructor
  · rintro ⟨p, hp, h, hpos, hU⟩
    have hr := rel_of_mk_eq hp
    exact ⟨mem_of_wt_pos q (hr.1 ▸ hpos), hr.1 ▸ hpos, hr.2 i h _ hpos ▸ hU⟩
  · exact fun h => ⟨q, rfl, h⟩

theorem isOpen_labSet (i : ℕ) {U : Set G} (hU : IsOpen U) : IsOpen (labSet i U : Set (Join S G)) := by
  refine isOpen_iff_pieces.2 fun F => ?_
  simp only [mk_mem_labSet_iff]
  by_cases h : i ∈ F.1
  · have : {x : Piece G F.1 | ∃ h : i ∈ F.1, 0 < wt (⟨F, x⟩ : Rep S G) i ∧ x.1 ⟨i, h⟩ ∈ U} =
        {x | 0 < x.2.1 ⟨i, h⟩} ∩ {x | x.1 ⟨i, h⟩ ∈ U} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, wt_of_mem (⟨F, x⟩ : Rep S G) h]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h, h1, h2⟩⟩
    rw [this]
    exact (isOpen_lt continuous_const ((continuous_apply _).comp
      (continuous_subtype_val.comp continuous_snd))).inter
      (hU.preimage ((continuous_apply _).comp continuous_fst))
  · have : {x : Piece G F.1 | ∃ h : i ∈ F.1, 0 < wt (⟨F, x⟩ : Rep S G) i ∧ x.1 ⟨i, h⟩ ∈ U} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨h', _⟩ => h h'
    rw [this]; exact isOpen_empty

/-- **Hausdorff.** The join of a Hausdorff space is Hausdorff (no local compactness needed). -/
theorem t2Space_join [T2Space G] : T2Space (Join S G) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  have hn : ¬ Rel p q := fun h => hxy (mk_eq_mk_iff.2 h)
  by_cases hw : wt p = wt q
  · have hl : ¬ LabEq p q := fun h => hn ⟨hw, h⟩
    simp only [LabEq, not_forall] at hl
    obtain ⟨i, hp, hq, hpos, hne⟩ := hl
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
    refine ⟨labSet i U, labSet i V, isOpen_labSet i hU, isOpen_labSet i hV,
      (mk_mem_labSet_iff i U p).2 ⟨hp, hpos, hpU⟩,
      (mk_mem_labSet_iff i V q).2 ⟨hq, hw ▸ hpos, hqV⟩, Set.disjoint_left.2 ?_⟩
    intro z hzU hzV
    obtain ⟨r, rfl⟩ := mk_surjective z
    obtain ⟨h1, _, h2⟩ := (mk_mem_labSet_iff i U r).1 hzU
    obtain ⟨_, _, h3⟩ := (mk_mem_labSet_iff i V r).1 hzV
    exact Set.disjoint_left.1 hUV h2 h3
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hi
    exact ⟨(fun z => wtJ z i) ⁻¹' U, (fun z => wtJ z i) ⁻¹' V,
      hU.preimage (continuous_wtJ i), hV.preimage (continuous_wtJ i), hpU, hqV,
      hUV.preimage _⟩

instance [T2Space G] : T2Space (Join S G) := t2Space_join

/-! ### Compact generation -/

instance [T2Space G] [LocallyCompactSpace G] (F : Finset ℕ) : LocallyCompactSpace (Piece G F) :=
  inferInstance

/-- Each piece is a `k`-space: for Hausdorff locally compact `G` its ordinary product topology is
already the compactly generated product topology. -/
theorem isGeneratedBy_piece [T2Space G] [LocallyCompactSpace G] (F : Finset ℕ) :
    IsGeneratedBy tests.{u} (Piece G F) :=
  isGeneratedBy_of_locallyCompact _

theorem isGeneratedBy_join [T2Space G] [LocallyCompactSpace G] :
    IsGeneratedBy tests.{u} (Join S G) := by
  have : ∀ F : Idx S, IsGeneratedBy tests.{u} (Piece G F.1) := fun F => isGeneratedBy_piece F.1
  have : IsGeneratedBy tests.{u} (Rep S G) := isGeneratedBy_sigma
  exact isGeneratedBy_of_isQuotientMap isQuotientMap_mk

/-! ### The empty index set -/

omit [TopologicalSpace G] in
instance isEmpty_join_empty : IsEmpty (Join (∅ : Set ℕ) G) :=
  ⟨fun z => by
    obtain ⟨p, -⟩ := mk_surjective z
    obtain ⟨i, hi⟩ := p.1.2.1
    exact p.1.2.2 hi⟩

omit [TopologicalSpace G] in
instance isEmpty_J_empty : IsEmpty (J ∅ G) := by
  rw [J, Finset.coe_empty]; infer_instance

end StableAdams.ArithmeticFractureSquare.TopJoin
