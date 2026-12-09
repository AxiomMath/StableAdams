module

public import StableAdams.Topology.Homotopy.Excision.SubspacePair
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import StableAdams.Topology.Homotopy.Excision.CW.TwoCell

@[expose] public section

/-!
# Excision for a first-side layer against arbitrary second sides

Setting: subcomplexes `P ≤ Q, R` of a Hausdorff relative CW complex `W`, `Q ∩ R = P`, all cells of
`Q` not in `P` of dimension `r + 1` (any number). The actual inclusion `(Q, P) → (Q ∪ R, R)`:

* `PR_finite_layer`: when the cells of `R` not in `P` all have dimension `a + 1`, for the
  subcomplex `addCells P (a+1) (S ∩ G)` spanned by `P` and the cells of a finite set `S` (`G` = the
  cells of `R` not in `P`), range `r + a`: one cell at a time by `PR_twoCell` (the new base
  contains the previous cells), composed with `PR.comp`;
* `PR_layer`: the same for all of `R`, by compact exhaustion (`PR_of_directed`) over finite sets
  of cells (a compact set meets finitely many cells, `finite_cellsMeeting_of_isCompact`);
* `PR_layer_arbitrary`: when the cells of `R` not in `P` all have dimension `≥ s + 1`, range
  `r + s`, through the relative skeleta `relSkel P R k = P ∪ (R ∩ W^{(<k)})` (each step a layer,
  by `PR_layer`) and compact exhaustion over `k` (a compact set lies in a finite skeleton,
  `exists_subset_skeletonLT_of_isCompact`).

No finiteness, cardinality or dimension bound is assumed.
-/

open Set Metric Topology CategoryTheory Limits RelCWComplex

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

/-! ### Sigma bookkeeping -/

theorem exists_sigma_eq {n m : ℕ} (i : cell W n) (h : n = m) :
    ∃ j : cell W m, (⟨n, i⟩ : Σ n, cell W n) = ⟨m, j⟩ := by
  subst h; exact ⟨i, rfl⟩

theorem mem_I_iff_of_sigma {E : Subcomplex W} {n m : ℕ} {i : cell W n} {j : cell W m}
    (h : (⟨n, i⟩ : Σ n, cell W n) = ⟨m, j⟩) : i ∈ E.I n ↔ j ∈ E.I m := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
  cases eq_of_heq h'
  rfl

/-! ### Adding cells to a subcomplex -/

/-- `P` together with the cells of `S` (all of dimension `m`, frontiers in `P`). -/
def addCells (P : Subcomplex W) (m : ℕ) (S : Set (cell W m))
    (hS : ∀ i ∈ S, cellFrontier m i ⊆ (P : Set X)) : Subcomplex W :=
  RelCWComplex.Subcomplex.mk' W ((P : Set X) ∪ ⋃ i ∈ S, openCell m i)
    (fun n => P.I n ∪ {i | (⟨n, i⟩ : Σ n, cell W n) ∈ Sigma.mk m '' S})
    (by
      rintro n ⟨i, hi | ⟨j, hj, hji⟩⟩
      · exact (Subcomplex.closedCell_subset_of_mem P hi).trans subset_union_left
      · have h : closedCell n i = closedCell m j := (closedCell_eq_of_sigma hji).symm
        change closedCell n i ⊆ _
        rw [h, ← cellFrontier_union_openCell_eq_closedCell]
        exact union_subset ((hS j hj).trans subset_union_left)
          (subset_union_of_subset_right (subset_biUnion_of_mem hj) _))
    (by
      ext x
      rw [mem_union_iUnion_openCell_iff]
      constructor
      · rintro (hD | ⟨n, i, hi | ⟨j, hj, hji⟩, hx⟩)
        · exact Or.inl (P.base_subset hD)
        · exact Or.inl (openCell_subset_of_mem_I P hi hx)
        · rw [← openCell_eq_of_sigma hji] at hx
          exact Or.inr (mem_biUnion hj hx)
      · rintro (hP | hx)
        · rcases (mem_subcomplex_iff_rel P x).1 hP with hD | ⟨n, i, hi, hx⟩
          · exact Or.inl hD
          · exact Or.inr ⟨n, i, Or.inl hi, hx⟩
        · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
          exact Or.inr ⟨m, j, Or.inr ⟨j, hj, rfl⟩, hx⟩)

theorem coe_addCells (P : Subcomplex W) (m : ℕ) (S : Set (cell W m))
    (hS : ∀ i ∈ S, cellFrontier m i ⊆ (P : Set X)) :
    (addCells P m S hS : Set X) = (P : Set X) ∪ ⋃ i ∈ S, openCell m i := rfl

theorem addCells_I (P : Subcomplex W) (m : ℕ) (S : Set (cell W m))
    (hS : ∀ i ∈ S, cellFrontier m i ⊆ (P : Set X)) (n : ℕ) :
    (addCells P m S hS).I n = P.I n ∪ {i | (⟨n, i⟩ : Σ n, cell W n) ∈ Sigma.mk m '' S} := rfl

theorem le_addCells (P : Subcomplex W) (m : ℕ) (S : Set (cell W m))
    (hS : ∀ i ∈ S, cellFrontier m i ⊆ (P : Set X)) : P ≤ addCells P m S hS :=
  SetLike.coe_subset_coe.1 subset_union_left

theorem sigma_mem_image_iff {m : ℕ} {S : Set (cell W m)} {i : cell W m} :
    (⟨m, i⟩ : Σ n, cell W n) ∈ Sigma.mk m '' S ↔ i ∈ S := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [eq_of_heq (Sigma.mk.inj h).2] at hj; exact hj
  · intro hi; exact ⟨i, hi, rfl⟩

/-! ### Finitely many second-side cells of one dimension -/

section FiniteLayer

variable {P Q R : Subcomplex W} {r m : ℕ} (hPQ : P ≤ Q)
  (hlayQ : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = r + 1) (hPR : P ≤ R)
  (hlayR : ∀ n (i : cell W n), i ∈ R.I n → i ∉ P.I n → n = m)
  (hQR : (Q : Set X) ∩ R = P)

/-- The second-side cells. -/
def goodCells (P R : Subcomplex W) (m : ℕ) : Set (cell W m) := {i | i ∈ R.I m ∧ i ∉ P.I m}

include hPR hlayR in
theorem frontier_good (S : Set (cell W m)) :
    ∀ i ∈ S ∩ goodCells P R m, cellFrontier m i ⊆ (P : Set X) :=
  fun _ hi => cellFrontier_subset_of_layer hPR hlayR hi.2.1

/-- The stage `P ∪ (cells of S ∩ G)`. -/
abbrev stage (S : Set (cell W m)) : Subcomplex W :=
  addCells P m (S ∩ goodCells P R m) (frontier_good hPR hlayR S)

include hPR hlayR in
theorem stage_le (S : Set (cell W m)) : (stage hPR hlayR S : Set X) ⊆ R := by
  rw [coe_addCells]
  refine union_subset (SetLike.coe_subset_coe.2 hPR) (iUnion₂_subset fun i hi => ?_)
  exact openCell_subset_of_mem_I R hi.2.1

include hPQ hlayQ hQR in
theorem PR_finite_layer {a : ℕ} (ha : m = a + 1) (S : Finset (cell W m)) :
    PR (P : Set X) Q (stage hPR hlayR (S : Set (cell W m)))
      ((Q : Set X) ∪ stage hPR hlayR (S : Set (cell W m))) (r + a) := by
  classical
  subst ha
  induction S using Finset.induction_on with
  | empty =>
    have h : (stage hPR hlayR ((∅ : Finset (cell W (a + 1))) : Set (cell W (a + 1))) : Set X) =
        P := by
      rw [coe_addCells]; simp
    rw [h, union_eq_left.2 (SetLike.coe_subset_coe.2 hPQ)]
    exact PR_refl _ _ _
  | insert c S hcS ih =>
    by_cases hc : c ∈ goodCells P R (a + 1)
    · -- one more cell
      set RS := stage hPR hlayR (S : Set (cell W (a + 1))) with hRS
      set RI := stage hPR hlayR ((insert c S : Finset (cell W (a + 1))) : Set (cell W (a + 1)))
        with hRI
      have hRSI : RS ≤ RI := by
        refine SetLike.coe_subset_coe.1 ?_
        rw [hRS, hRI, coe_addCells, coe_addCells]
        refine union_subset_union_right _ (biUnion_subset_biUnion_left ?_)
        exact inter_subset_inter_left _ (by simp)
      have hPRS : P ≤ RS := le_addCells _ _ _ _
      have step := PR_twoCell (P := RS) (Q := Q ⊔ RS) (R := RI) (r := r) (a := a)
        le_sup_right
        (by
          intro n i hi hiR
          rcases hi with hi | hi
          · exact hlayQ n i hi (fun h => hiR (Or.inl h))
          · exact absurd hi hiR)
        hRSI c
        (Or.inr ⟨c, ⟨Finset.mem_insert_self c S, hc⟩, rfl⟩)
        (by
          rintro (h | h)
          · exact hc.2 h
          · exact hcS (sigma_mem_image_iff.1 h).1)
        (by
          intro n i hi hiS
          rcases hi with hi | ⟨j, ⟨hj, hjG⟩, hji⟩
          · exact absurd (Or.inl hi) hiS
          · rcases Finset.mem_insert.1 hj with rfl | hjS
            · exact hji.symm
            · exact absurd (Or.inr ⟨j, ⟨hjS, hjG⟩, hji⟩) hiS)
        (by
          rw [Subcomplex.coe_sup']
          apply subset_antisymm
          · rintro x ⟨hxQ | hxS, hxI⟩
            · have : x ∈ (P : Set X) := hQR ▸ ⟨hxQ, stage_le hPR hlayR _ hxI⟩
              exact SetLike.coe_subset_coe.2 hPRS this
            · exact hxS
          · intro x hx
            exact ⟨Or.inr hx, SetLike.coe_subset_coe.2 hRSI hx⟩)
      have hU : ((Q ⊔ RS : Subcomplex W) : Set X) ∪ RI = (Q : Set X) ∪ RI := by
        rw [Subcomplex.coe_sup', union_assoc,
          union_eq_right.2 (SetLike.coe_subset_coe.2 hRSI)]
      rw [Subcomplex.coe_sup'] at step hU
      rw [hU] at step
      have := ih.comp step (subset_union_right) (subset_union_left)
        (SetLike.coe_subset_coe.2 hPRS) (union_subset_union_right _
          (SetLike.coe_subset_coe.2 hRSI)) (SetLike.coe_subset_coe.2 hRSI)
      rwa [min_self] at this
    · have h : (stage hPR hlayR ((insert c S : Finset (cell W (a + 1))) :
          Set (cell W (a + 1))) : Set X) = stage hPR hlayR (S : Set (cell W (a + 1))) := by
        rw [coe_addCells, coe_addCells, Finset.coe_insert, insert_inter_of_notMem hc]
      rw [h]; exact ih

end FiniteLayer

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
