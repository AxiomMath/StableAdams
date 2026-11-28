module

public import StableAdams.Topology.Homotopy.Excision.CW.FiniteLayer
public import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.CellularApproximation.Relative
import StableAdams.Topology.CWComplex.Classical.CellLayer

@[expose] public section

/-!
# Layer excision against arbitrary second sides

This file contains `PR_layer` (a whole layer of second-side cells, by compact exhaustion
over finite sets of cells), the relative skeleta `relSkel P R k = P ∪ (R ∩ W^{(<k)})`, and
`PR_layer_arbitrary` (second side with cells of all dimensions `≥ s + 1`, by compact exhaustion
over the relative skeleta).
-/

open Set Metric Topology CategoryTheory Limits RelCWComplex

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

section Layer

variable {P Q R : Subcomplex W} {r m : ℕ} (hPQ : P ≤ Q)
  (hlayQ : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = r + 1) (hPR : P ≤ R)
  (hlayR : ∀ n (i : cell W n), i ∈ R.I n → i ∉ P.I n → n = m)
  (hQR : (Q : Set X) ∩ R = P)

include hPR in
theorem stage_mono : Monotone fun S : Finset (cell W m) =>
    (stage hPR hlayR (S : Set (cell W m)) : Set X) := by
  intro S S' hSS'
  simp only [coe_addCells]
  exact union_subset_union_right _ (biUnion_subset_biUnion_left
    (inter_subset_inter_left _ (Finset.coe_subset.2 hSS')))

include hPQ hlayQ hPR hlayR hQR in
/-- **A whole second-side layer.** -/
theorem PR_layer {a : ℕ} (ha : m = a + 1) :
    PR (P : Set X) Q R ((Q : Set X) ∪ R) (r + a) := by
  classical
  have hPQs : (P : Set X) ⊆ Q := SetLike.coe_subset_coe.2 hPQ
  have hPRs : (P : Set X) ⊆ R := SetLike.coe_subset_coe.2 hPR
  have hst : ∀ S : Finset (cell W m), (P : Set X) ⊆ stage hPR hlayR (S : Set (cell W m)) :=
    fun S => subset_union_left
  refine PR_of_directed (ι := Finset (cell W m)) (fun _ => (P : Set X)) (fun _ => (Q : Set X))
    (fun S => (stage hPR hlayR (S : Set (cell W m)) : Set X))
    (fun S => (Q : Set X) ∪ stage hPR hlayR (S : Set (cell W m)))
    (fun _ => hPQs) (fun _ => subset_union_right) (fun _ => subset_union_left) hst
    (fun _ => subset_rfl) (fun _ => subset_rfl)
    (fun S => union_subset_union_right _ (stage_le hPR hlayR _)) (fun S => stage_le hPR hlayR _)
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (fun _ _ h => union_subset_union_right _ (stage_mono hPR hlayR h))
    (fun _ _ h => stage_mono hPR hlayR h)
    (fun K _ hK => ⟨∅, hK, inter_subset_right⟩) ?_
    (fun S => PR_finite_layer hPQ hlayQ hPR hlayR hQR ha S)
  intro K hKc hK
  have hfin := (StableAdams.ArithmeticFractureSquare.CWHEP.finite_cellsMeeting_of_isCompact (C := W) hKc).preimage
    (f := fun e : cell W m => (⟨m, e⟩ : Σ n, cell W n))
    (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  refine ⟨hfin.toFinset, ?_⟩
  have key : ∀ x ∈ K, x ∈ (R : Set X) →
      x ∈ (stage hPR hlayR ((hfin.toFinset : Finset (cell W m)) : Set (cell W m)) : Set X) := by
    intro x hxK hxR
    rcases (mem_subcomplex_iff_rel R x).1 hxR with hD | ⟨n, i, hiR, hxi⟩
    · exact hst _ (P.base_subset hD)
    · by_cases hiP : i ∈ P.I n
      · exact hst _ (openCell_subset_of_mem_I P hiP hxi)
      · obtain ⟨j, hj⟩ := exists_sigma_eq i (hlayR n i hiR hiP)
        rw [openCell_eq_of_sigma hj] at hxi
        rw [mem_I_iff_of_sigma hj] at hiR hiP
        refine Or.inr (mem_biUnion (x := j) ⟨?_, hiR, hiP⟩ hxi)
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨x, hxK, hxi⟩
  refine ⟨fun x hx => ?_, fun x hx => key x hx.1 hx.2⟩
  rcases hK hx with hxQ | hxR
  · exact Or.inl hxQ
  · exact Or.inr (key x hx hxR)

end Layer

/-! ### Relative skeleta -/

/-- **The relative skeleton** `P ∪ (R ∩ W^{(<k)})`. -/
def relSkel (P R : Subcomplex W) (k : ℕ) : Subcomplex W := P ⊔ (R ⊓ skeletonLT W k)

theorem coe_relSkel (P R : Subcomplex W) (k : ℕ) :
    (relSkel P R k : Set X) = (P : Set X) ∪ ((R : Set X) ∩ skeletonLT W k) := rfl

theorem relSkel_I (P R : Subcomplex W) (k n : ℕ) :
    (relSkel P R k).I n = P.I n ∪ (R.I n ∩ {_i | (n : ℕ∞) < k}) := by
  change P.I n ∪ (R.I n ∩ (skeletonLT W k).I n) = _
  rw [skeletonLT_I]

theorem relSkel_mono (P R : Subcomplex W) : Monotone fun k => (relSkel P R k : Set X) := by
  intro k l hkl
  simp only [coe_relSkel]
  exact union_subset_union_right _ (inter_subset_inter_right _
    (skeletonLT_mono (C := W) (by exact_mod_cast hkl)))

theorem le_relSkel (P R : Subcomplex W) (k : ℕ) : (P : Set X) ⊆ relSkel P R k :=
  subset_union_left

theorem relSkel_subset {P R : Subcomplex W} (hPR : P ≤ R) (k : ℕ) :
    (relSkel P R k : Set X) ⊆ R :=
  union_subset (SetLike.coe_subset_coe.2 hPR) inter_subset_left

theorem relSkel_zero {P R : Subcomplex W} : (relSkel P R 0 : Set X) = P := by
  rw [coe_relSkel]
  apply union_eq_left.2
  rintro x ⟨-, hx⟩
  have : x ∈ D₀ := by
    have h := skeletonLT_zero_eq_base (C := W)
    rw [Nat.cast_zero] at hx
    rw [← h]; exact hx
  exact P.base_subset this

/-- The step `relSkel k → relSkel (k + 1)` adds only `k`-cells. -/
theorem relSkel_step_layer {P R : Subcomplex W} (k : ℕ) :
    ∀ n (i : cell W n), i ∈ (relSkel P R (k + 1)).I n → i ∉ (relSkel P R k).I n → n = k := by
  intro n i hi hni
  rw [relSkel_I] at hi hni
  rcases hi with hi | ⟨hiR, hlt⟩
  · exact absurd (Or.inl hi) hni
  · have hlt' : n < k + 1 := by exact_mod_cast hlt
    by_contra hne
    have : n < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt') hne
    exact hni (Or.inr ⟨hiR, by simp only [mem_ofPred_eq]; exact_mod_cast this⟩)

theorem relSkel_cells {P R : Subcomplex W} (k : ℕ) :
    ∀ n (i : cell W n), i ∈ (relSkel P R k).I n → i ∉ P.I n → i ∈ R.I n := by
  intro n i hi hiP
  rw [relSkel_I] at hi
  rcases hi with hi | ⟨hiR, -⟩
  · exact absurd hi hiP
  · exact hiR

/-- Points of `R` in a skeleton lie in the relative skeleton. -/
theorem mem_relSkel {P R : Subcomplex W} {k : ℕ} {x : X} (hxR : x ∈ (R : Set X))
    (hx : x ∈ (skeletonLT W k : Set X)) : x ∈ (relSkel P R k : Set X) := Or.inr ⟨hxR, hx⟩

/-- Compact subsets of `R` lie in a relative skeleton. -/
theorem exists_relSkel_of_isCompact (P R : Subcomplex W) {K : Set X} (hK : IsCompact K)
    (hKW : K ⊆ W) : ∃ N : ℕ, K ∩ R ⊆ (relSkel P R N : Set X) := by
  obtain ⟨N, hN⟩ := StableAdams.ArithmeticFractureSquare.CWHEP.exists_subset_skeletonLT_of_isCompact (C := W) hK hKW
  exact ⟨N, fun x hx => mem_relSkel hx.2 (hN hx.1)⟩

/-! ### Arbitrary second sides -/

section Arbitrary

variable {P Q R : Subcomplex W} {r s : ℕ} (hPQ : P ≤ Q)
  (hlayQ : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = r + 1) (hPR : P ≤ R)
  (hdimR : ∀ n (i : cell W n), i ∈ R.I n → i ∉ P.I n → s + 1 ≤ n)
  (hQR : (Q : Set X) ∩ R = P)

include hPQ hlayQ hPR hdimR hQR in
theorem PR_relSkel (k : ℕ) :
    PR (P : Set X) Q (relSkel P R k) ((Q : Set X) ∪ relSkel P R k) (r + s) := by
  have hPQs : (P : Set X) ⊆ Q := SetLike.coe_subset_coe.2 hPQ
  induction k with
  | zero =>
    rw [relSkel_zero, union_eq_left.2 hPQs]
    exact PR_refl _ _ _
  | succ k ih =>
    set Rk := relSkel P R k with hRk
    set Rk1 := relSkel P R (k + 1) with hRk1
    have hRR : (Rk : Set X) ⊆ Rk1 := relSkel_mono P R (Nat.le_succ k)
    by_cases hk : s + 1 ≤ k
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      have hRkle : Rk ≤ Rk1 := SetLike.coe_subset_coe.1 hRR
      have step := PR_layer (P := Rk) (Q := Q ⊔ Rk) (R := Rk1) (r := r) (m := a + 1)
        le_sup_right
        (by
          intro n i hi hiR
          rcases hi with hi | hi
          · exact hlayQ n i hi (fun h => hiR ((relSkel_I P R _ n).symm ▸ Or.inl h))
          · exact absurd hi hiR)
        hRkle (relSkel_step_layer (a + 1))
        (by
          rw [Subcomplex.coe_sup']
          apply subset_antisymm
          · rintro x ⟨hxQ | hxS, hxI⟩
            · have : x ∈ (P : Set X) := hQR ▸ ⟨hxQ, relSkel_subset hPR _ hxI⟩
              exact le_relSkel P R _ this
            · exact hxS
          · intro x hx
            exact ⟨Or.inr hx, hRR hx⟩) rfl
      have hU : ((Q ⊔ Rk : Subcomplex W) : Set X) ∪ Rk1 = (Q : Set X) ∪ Rk1 := by
        rw [Subcomplex.coe_sup', union_assoc, union_eq_right.2 hRR]
      rw [Subcomplex.coe_sup'] at step hU
      rw [hU] at step
      have := ih.comp (step.mono (by omega : r + s ≤ r + a)) subset_union_right
        subset_union_left (le_relSkel P R _) (union_subset_union_right _ hRR) hRR
      rwa [min_self] at this
    · have heq : (Rk1 : Set X) = Rk := by
        apply subset_antisymm _ hRR
        rintro x (hxP | ⟨hxR, hxs⟩)
        · exact le_relSkel P R _ hxP
        · rcases mem_skeletonLT_iff.1 hxs with hD | ⟨l, hl, i, hxi⟩
          · exact le_relSkel P R _ (P.base_subset hD)
          · have hl' : l < k + 1 := by exact_mod_cast hl
            rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hlk | rfl
            · exact mem_relSkel hxR (skeletonLT_mono (C := W)
                (by exact_mod_cast (Nat.succ_le_of_lt hlk)) (openCell_subset_skeletonLT l i hxi))
            · have hiR := mem_I_of_mem_openCell R hxi hxR
              by_cases hiP : i ∈ P.I l
              · exact le_relSkel P R _ (openCell_subset_of_mem_I P hiP hxi)
              · exact absurd (hdimR l i hiR hiP) (by omega)
      rw [heq]; exact ih

include hPQ hlayQ hPR hdimR hQR in
/-- **First-side layer, arbitrary second side.** -/
theorem PR_layer_arbitrary : PR (P : Set X) Q R ((Q : Set X) ∪ R) (r + s) := by
  have hPQs : (P : Set X) ⊆ Q := SetLike.coe_subset_coe.2 hPQ
  refine PR_of_directed (ι := ℕ) (fun _ => (P : Set X)) (fun _ => (Q : Set X))
    (fun k => (relSkel P R k : Set X)) (fun k => (Q : Set X) ∪ relSkel P R k)
    (fun _ => hPQs) (fun _ => subset_union_right) (fun _ => subset_union_left)
    (fun k => le_relSkel P R k) (fun _ => subset_rfl) (fun _ => subset_rfl)
    (fun k => union_subset_union_right _ (relSkel_subset hPR k)) (fun k => relSkel_subset hPR k)
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (fun _ _ h => union_subset_union_right _ (relSkel_mono P R h))
    (fun _ _ h => relSkel_mono P R h)
    (fun K _ hK => ⟨0, hK, inter_subset_right⟩) ?_
    (fun k => PR_relSkel hPQ hlayQ hPR hdimR hQR k)
  intro K hKc hK
  have hKW : K ⊆ W := hK.trans (union_subset Q.subset_complex R.subset_complex)
  obtain ⟨N, hN⟩ := exists_relSkel_of_isCompact P R hKc hKW
  refine ⟨N, fun x hx => ?_, hN⟩
  rcases hK hx with hxQ | hxR
  · exact Or.inl hxQ
  · exact Or.inr (hN ⟨hx, hxR⟩)

end Arbitrary

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
