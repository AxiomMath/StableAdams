module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.Triad
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.PL.LocalAffineNormalForm

@[expose] public section

/-!
# Local affine normal form of a cube in the two-cell triad

Application of `cube-local-affine-normal-form` (`RelativeCategoryHammocks.CubeLocal.cubeLocalAffine`, the
conditional ambient-open contract) inside `D = B ∪_A C`. The **ambient openness** of the charts is
supplied honestly: the charts are the open first cells `openCell k` of `D` regarded as the
attachment of the first cells to `C` (`attachDC`), and the open second cell of `D` regarded as
the attachment of the second cell to `B` (`attachDB`); each is open in `D`
(`CellAttach.isOpen_openCell`: its preimages under the characteristic map and the base inclusion
are the open ball and `∅`). The charts used are only the finitely many first cells met by the
cube (`CellAttach.finite_cells_of_isCompact`, no cardinality bound on `K`) and the second cell.

`NF g'` records the normal form: the selected cells `e : Fin N → K`, the homotopy `H : g' ≃ g`
fixed off the charts and keeping every chart point in its chart, and the finite affine chart
data of `g` in all selected charts. The derived consequences (`H_mem_C`, `H_mem_B`, `H_base`,
`H_not_mem_unselected`) are the face conditions used by the excision argument.
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Type u}
  {A B C D : TopCat.{u}}
  {hB : CellAttach (E := E) (K := K) A B} {hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C}
  {iB : B ⟶ D} {iC : C ⟶ D} {sq : IsPushout hB.j hC.j iB iC}
  {r s : ℕ}

/-- The open first cells of `D`. -/
abbrev αcell (sq : IsPushout hB.j hC.j iB iC) (k : K) : Set D := (attachDC hB hC sq).openCell k

/-- The open second cell of `D`. -/
abbrev qcell (sq : IsPushout hB.j hC.j iB iC) : Set D :=
  (attachDB hB hC sq).openCell PUnit.unit

lemma αcell_disjoint_C (k : K) : Disjoint (αcell sq k) (range iC) := openCellDC_disjoint_C hB hC sq k

lemma qcell_disjoint_B : Disjoint (qcell sq) (range iB) := openCellDB_disjoint_B hB hC sq _

lemma qcell_subset_C : qcell sq ⊆ range iC := openCellDB_subset hB hC sq _

lemma αcell_subset_B (k : K) : αcell sq k ⊆ range iB := openCellDC_subset hB hC sq k

lemma αcell_disjoint_qcell (k : K) : Disjoint (αcell sq k) (qcell sq) :=
  Set.disjoint_of_subset_right qcell_subset_C (αcell_disjoint_C k)

/-- **Local affine normal form data** of a cube `g'` of `D`. -/
structure NF (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    (sq : IsPushout hB.j hC.j iB iC) [T2Space D] {m : ℕ} (g' : C(Fin (m + 1) → I, D)) where
  N : ℕ
  e : Fin N → K
  e_inj : Function.Injective e
  e_surj : ∀ k x, g' x ∈ αcell sq k → ∃ i, e i = k
  g : C(Fin (m + 1) → I, D)
  H : g'.Homotopy g
  fixed : ∀ t x, (∀ k, g' x ∉ αcell sq k) → g' x ∉ qcell sq → H (t, x) = g' x
  inα : ∀ k t x, g' x ∈ αcell sq k → H (t, x) ∈ αcell sq k
  inq : ∀ t x, g' x ∈ qcell sq → H (t, x) ∈ qcell sq
  Dα : ∀ i, FiniteAffineChartData g ((attachDC hB hC sq).cellChart hr (e i))
  Dq : FiniteAffineChartData g ((attachDB hB hC sq).cellChart hs PUnit.unit)

/-- **Existence of the normal form** (via `cubeLocalAffine` in the open cell charts). -/
theorem exists_NF (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    (sq : IsPushout hB.j hC.j iB iC) [T2Space D] {m : ℕ} (g' : C(Fin (m + 1) → I, D)) :
    Nonempty (NF hr hs sq g') := by
  classical
  have hfin := (attachDC hB hC sq).finite_cells_of_isCompact (isCompact_range g'.continuous)
  set S := hfin.toFinset
  let eqv := S.equivFin.symm
  let N := S.card
  let e : Fin N → K := fun i => (eqv i : K)
  have he_inj : Function.Injective e := fun i j h => eqv.injective (Subtype.ext h)
  have he_surj : ∀ k x, g' x ∈ αcell sq k → ∃ i, e i = k := by
    intro k x hx
    have hk : k ∈ S := hfin.mem_toFinset.2 ⟨g' x, ⟨x, rfl⟩, hx⟩
    exact ⟨eqv.symm ⟨k, hk⟩, by simp [e]⟩
  let a : Option (Fin N) → ℕ := fun o => Option.elim o (s + 1) (fun _ => r + 1)
  let χ : ∀ o, CellChart D (a o) := fun o =>
    match o with
    | none => (attachDB hB hC sq).cellChart hs PUnit.unit
    | some i => (attachDC hB hC sq).cellChart hr (e i)
  have hχe : ∀ o, (χ o).e = Option.elim o (qcell sq) (fun i => αcell sq (e i)) := by
    intro o; cases o <;> rfl
  have he : ∀ o, IsOpen (χ o).e := by
    intro o
    rw [hχe]
    cases o
    · exact (attachDB hB hC sq).isOpen_openCell _
    · exact (attachDC hB hC sq).isOpen_openCell _
  have hdisj : Pairwise fun o o' => Disjoint (χ o).e (χ o').e := by
    intro o o' hne
    rw [hχe, hχe]
    cases o <;> cases o'
    · exact absurd rfl hne
    · exact (αcell_disjoint_qcell _).symm
    · exact αcell_disjoint_qcell _
    · rename_i i j
      exact (attachDC hB hC sq).openCell_disjoint fun h => hne (congrArg some (he_inj h))
  obtain ⟨g, H, hfix, hin, hdata⟩ := StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CubeLocal.cubeLocalAffine g' χ he hdisj
  refine ⟨{
    N := N, e := e, e_inj := he_inj, e_surj := he_surj, g := g, H := H,
    fixed := fun t x hα hq => hfix t x fun o => ?_,
    inα := fun k t x hx => ?_, inq := fun t x hx => ?_,
    Dα := fun i => (hdata (some i)).some, Dq := (hdata none).some }⟩
  · rw [hχe]; cases o
    · exact hq
    · exact hα _
  · obtain ⟨i, rfl⟩ := he_surj k x hx
    exact hin (some i) t x hx
  · exact hin none t x hx

section Consequences

variable {hr : Module.finrank ℝ E = r + 1} {hs : Module.finrank ℝ F = s + 1} [T2Space D]
  {m : ℕ} {g' : C(Fin (m + 1) → I, D)} (nf : NF hr hs sq g')

lemma NF.not_mem_α_of_C {z : D} (hz : z ∈ range iC) (k : K) : z ∉ αcell sq k :=
  fun h => Set.disjoint_left.1 (αcell_disjoint_C k) h hz

lemma NF.not_mem_q_of_B {z : D} (hz : z ∈ range iB) : z ∉ qcell sq :=
  fun h => Set.disjoint_left.1 qcell_disjoint_B h hz

include nf in
/-- Points of `C` stay in `C`. -/
lemma NF.H_mem_C {x} (hx : g' x ∈ range iC) (t : I) : nf.H (t, x) ∈ range iC := by
  by_cases hq : g' x ∈ qcell sq
  · exact qcell_subset_C (nf.inq t x hq)
  · rw [nf.fixed t x (fun k => NF.not_mem_α_of_C hx k) hq]; exact hx

include nf in
/-- Points of `B` stay in `B`. -/
lemma NF.H_mem_B {x} (hx : g' x ∈ range iB) (t : I) : nf.H (t, x) ∈ range iB := by
  by_cases hα : ∃ k, g' x ∈ αcell sq k
  · obtain ⟨k, hk⟩ := hα
    exact αcell_subset_B k (nf.inα k t x hk)
  · push Not at hα
    rw [nf.fixed t x hα (NF.not_mem_q_of_B hx)]; exact hx

include nf in
/-- Points of `A` are fixed. -/
lemma NF.H_fix_A {x} (hxB : g' x ∈ range iB) (hxC : g' x ∈ range iC) (t : I) :
    nf.H (t, x) = g' x :=
  nf.fixed t x (fun k => NF.not_mem_α_of_C hxC k) (NF.not_mem_q_of_B hxB)

include nf in
/-- Unselected first cells are never met. -/
lemma NF.H_not_mem_unselected {k : K} (hk : ∀ i, nf.e i ≠ k) (t : I) (x) :
    nf.H (t, x) ∉ αcell sq k := by
  intro h
  by_cases hα : ∃ k', g' x ∈ αcell sq k'
  · obtain ⟨k', hk'⟩ := hα
    obtain ⟨i, rfl⟩ := nf.e_surj k' x hk'
    have h' := nf.inα _ t x hk'
    exact Set.disjoint_left.1 ((attachDC hB hC sq).openCell_disjoint (hk i)) h' h
  · push Not at hα
    by_cases hq : g' x ∈ qcell sq
    · exact Set.disjoint_left.1 (αcell_disjoint_qcell k) h (nf.inq t x hq)
    · rw [nf.fixed t x hα hq] at h
      obtain ⟨i, hi⟩ := nf.e_surj k x h
      exact hk i hi

lemma NF.g_apply (x) : nf.g x = nf.H (1, x) := (nf.H.apply_one x).symm

lemma NF.H_zero (x) : nf.H (0, x) = g' x := nf.H.apply_zero x

end Consequences

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
