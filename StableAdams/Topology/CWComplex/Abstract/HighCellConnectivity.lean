module

public import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment

@[expose] public section

/-!
# High-dimensional cells preserve connectivity, categorical model without separation axioms

For a family of categorical relative CW pairs `c i : TopCat.RelativeCWComplex (j i)` whose
relative cells all have dimension at least two (no cells are attached at steps `0` and `1`), and
continuous `a_i : A_i → X`, the actual attachment `CatAttach` (the quotient
`(Σ i, B_i ⊕ X)/(j_i z ∼ a_i z)`) is path-connected, resp. simply connected, when `X` is. The proof
passes through the pushed-out tower of disk attachments (`towerHomeo`, stage `0` is the actual
base inclusion), each of whose steps attaches disks of dimension `≥ 2`.

For a sequence of such attachments (`IsHighCatAttachStep`), the ordinary colimit with the weak
final topology is path-connected, resp. simply connected, when `X_0` is.

Neither well-pointedness nor compact generation of `X` is used; the theorems are stated without
these hypotheses, so they apply in particular to well-pointed compactly generated spaces.
-/

open CategoryTheory Limits Topology Set Metric unitInterval
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### A single attachment -/

section Single

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

/-- **The tower steps are disk steps of dimension `≥ d`** as soon as no pair has cells attached
at a step `n < d`. -/
theorem isDiskStep_towerStep {d : ℕ} (hd : ∀ i, ∀ n < d, IsEmpty (pairCells c n i).ι) (n : ℕ) :
    IsDiskStep.{u} d (towerStep c a n) :=
  ⟨Σ i, (pairCells c n i).ι, fun _ => n, towerAtt c n (tower c a n), Homeomorph.refl _,
    fun k => by
      by_contra h
      simp only at h
      exact (hd k.1 n (by omega)).false k.2,
    fun _ => rfl⟩

/-- **High-cell connectivity, a single categorical attachment.** If no pair has relative
cells of dimension `0` or `1`, the actual attachment `X ∪ ⊔ B_i` is path-connected, resp. simply
connected, when `X` is. No separation axiom on `X` or on the pairs. -/
theorem cw_high_cell_connectivity_catAttach
    (hdim : ∀ i, IsEmpty (pairCells c 0 i).ι ∧ IsEmpty (pairCells c 1 i).ι) :
    (PathConnectedSpace X → PathConnectedSpace (CatAttach (isEmbedding_of_relCW c) a)) ∧
      (SimplyConnectedSpace X → SimplyConnectedSpace (CatAttach (isEmbedding_of_relCW c) a)) := by
  have hstep : ∀ n, IsDiskStep.{u} 2 (towerStep c a n) :=
    isDiskStep_towerStep c a fun i n hn => by
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact (hdim i).1
      · exact (hdim i).2
  have hc := cw_high_cell_connectivity_colim (towerStep c a) hstep
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : PathConnectedSpace (tower c a 0).1 := ‹PathConnectedSpace X›
    have := hc.1 this
    exact (towerHomeo c a).pathConnectedSpace
  · have : SimplyConnectedSpace (tower c a 0).1 := ‹SimplyConnectedSpace X›
    have := hc.2 this
    exact (towerHomeo c a).symm.toHomotopyEquiv.simplyConnectedSpace

end Single

/-! ### Sequential unions -/

section Sequences

/-- `j : P → Q` is, up to a homeomorphism of `Q`, the actual base inclusion `P → P ∪ ⊔ B_i` of an
attachment of a family of categorical relative CW pairs none of which has relative cells of
dimension `0` or `1`. -/
def IsHighCatAttachStep {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] (j : C(P, Q)) :
    Prop :=
  ∃ (ι : Type u) (A B : ι → TopCat.{u}) (jj : ∀ i, A i ⟶ B i)
    (c : ∀ i, TopCat.RelativeCWComplex (jj i)) (a : ∀ i, C(A i, P))
    (e : Q ≃ₜ CatAttach (isEmbedding_of_relCW c) a),
    (∀ i, IsEmpty (pairCells c 0 i).ι ∧ IsEmpty (pairCells c 1 i).ι) ∧
      ∀ z, e (j z) = catInBase (isEmbedding_of_relCW c) a z

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] {j : C(P, Q)}

theorem IsHighCatAttachStep.isCatAttachStep (h : IsHighCatAttachStep j) : IsCatAttachStep j := by
  obtain ⟨ι, A, B, jj, c, a, e, -, he⟩ := h
  exact ⟨ι, A, B, jj, c, a, e, he⟩

theorem IsHighCatAttachStep.pathConnectedSpace (h : IsHighCatAttachStep j)
    [PathConnectedSpace P] : PathConnectedSpace Q := by
  obtain ⟨ι, A, B, jj, c, a, e, hdim, -⟩ := h
  have := (cw_high_cell_connectivity_catAttach c a hdim).1 inferInstance
  exact e.symm.pathConnectedSpace

theorem IsHighCatAttachStep.simplyConnectedSpace (h : IsHighCatAttachStep j)
    [SimplyConnectedSpace P] : SimplyConnectedSpace Q := by
  obtain ⟨ι, A, B, jj, c, a, e, hdim, -⟩ := h
  have := (cw_high_cell_connectivity_catAttach c a hdim).2 inferInstance
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- **High-cell connectivity, sequential unions, categorical model.** For a sequence
`X_0 → X_1 → ⋯` of actual categorical attachments without relative cells of dimension `0` or `1`,
the colimit `X_∞ = Colim f` with the weak final topology is path-connected, resp. simply
connected, when `X_0` is. -/
theorem cw_high_cell_connectivity_colim_cat (hstep : ∀ n, IsHighCatAttachStep (f n)) :
    (PathConnectedSpace (X 0) → PathConnectedSpace (Colim f)) ∧
      (SimplyConnectedSpace (X 0) → SimplyConnectedSpace (Colim f)) := by
  refine ⟨fun h0 => pathConnectedSpace_colim f fun n => ?_, fun h0 => ?_⟩
  · induction n with
    | zero => exact h0
    | succ n ih => exact (hstep n).pathConnectedSpace
  · have hX : ∀ n, SimplyConnectedSpace (X n) := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih => exact (hstep n).simplyConnectedSpace
    exact simplyConnectedSpace_colim f (fun n => (hstep n).isCatAttachStep.props.1)
      (fun n => (hstep n).isCatAttachStep.props.2.1) hX

end Sequences

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.CWCat
