module

public import StableAdams.Topology.Homotopy.Excision.CW.Layer
import StableAdams.Topology.Homotopy.Excision.CW.Pi2Vanishing
import StableAdams.Topology.Homotopy.Excision.CW.SkeletalInduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `high-cell-relative-excision`

**Quantitative excision for arbitrary high-cell CW triads.** Let `W` be a Hausdorff (relative)
CW complex (Mathlib `RelCWComplex W D₀`, in particular any `CWComplex W`), `A ≤ B, C`
subcomplexes with `B ∩ C = A`, so that `D = B ⊔ C` (carrier `B ∪ C`) is their actual CW union
`B ∪_A C`. Suppose the cells of `B` not in `A` have dimension `≥ r + 1` and those of `C` not in
`A` dimension `≥ s + 1`, `r, s ≥ 2`. Then for every basepoint `a₀ ∈ A` the actual
inclusion-induced map of public relative cube groups

  `e_j = (incl)_* : π_j(B, A, a₀) → π_j(D, C, a₀)`,  `j = n + 3`,

is bijective for `3 ≤ j < r + s` and surjective for `j = r + s`. No cardinality,
local-finiteness or finite-dimension bound; components arbitrary.

Proof:
* first-side cells of one dimension, second side arbitrary: `PR_layer_arbitrary` (two-cell
  excision `PR_twoCell` through the bridge `LayerData.attach`, one second cell at a time,
  compact exhaustion over finite cell sets and over relative skeleta);
* first side by skeletal induction `B_k = relSkel A B k`, `D_k = B_k ∪ C`: the triple sequences of
  `(B_{k+1}, B_k, A)` and `(D_{k+1}, D_k, C)` with the weak four lemmas (`PR_step`), the outer
  maps being the layer case with bound `k - 1 ≥ r`, and `π₂(B_k, A) = 0` by cellular
  approximation (`pi2_trivial`) in the lowest degree;
* `(B, A) → (D, C)` by compact exhaustion over `k` (`PR_of_directed`).
All maps are the original inclusions; naturality is by composition of inclusions.
-/

open Set Topology RelCWComplex
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision StableAdams.ArithmeticFractureSquare.CWCylinder

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

section Triad

variable {A B C : Subcomplex W} {r s : ℕ} (hAB : A ≤ B) (hAC : A ≤ C)
  (hBC : (B : Set X) ∩ C = A)
  (hdimB : ∀ n (i : cell W n), i ∈ B.I n → i ∉ A.I n → r + 1 ≤ n)
  (hdimC : ∀ n (i : cell W n), i ∈ C.I n → i ∉ A.I n → s + 1 ≤ n)

include hAB hdimB in
theorem relSkel_eq_of_le {k : ℕ} (hk : k ≤ r + 1) : (relSkel A B k : Set X) = A := by
  apply subset_antisymm _ (le_relSkel A B k)
  rintro x (hxA | ⟨hxB, hxs⟩)
  · exact hxA
  · rcases mem_skeletonLT_iff.1 hxs with hD | ⟨l, hl, i, hxi⟩
    · exact A.base_subset hD
    · have hl' : l < k := by exact_mod_cast hl
      have hiB := mem_I_of_mem_openCell B hxi hxB
      by_cases hiA : i ∈ A.I l
      · exact openCell_subset_of_mem_I A hiA hxi
      · exact absurd (hdimB l i hiB hiA) (by omega)

include hAB hAC hBC hdimB hdimC in
theorem PR_relSkel_triad (hr : 2 ≤ r) (k : ℕ) :
    PR (A : Set X) (relSkel A B k) C ((relSkel A B k : Set X) ∪ C) (r + s) := by
  have hACs : (A : Set X) ⊆ C := SetLike.coe_subset_coe.2 hAC
  induction k with
  | zero =>
    rw [relSkel_eq_of_le hAB hdimB (Nat.zero_le _), union_eq_right.2 hACs]
    exact PR_self _ _ _
  | succ k ih =>
    by_cases hk : k + 1 ≤ r + 1
    · rw [relSkel_eq_of_le hAB hdimB hk, union_eq_right.2 hACs]
      exact PR_self _ _ _
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      set Bk := relSkel A B (a + 1) with hBk
      set Bk1 := relSkel A B (a + 1 + 1) with hBk1
      have hBB : (Bk : Set X) ⊆ Bk1 := relSkel_mono A B (Nat.le_succ _)
      have hBBle : Bk ≤ Bk1 := SetLike.coe_subset_coe.1 hBB
      -- the layer case for `(B_{k+1}, B_k) → (D_{k+1}, D_k)`
      have hlay := PR_layer_arbitrary (P := Bk) (Q := Bk1) (R := Bk ⊔ C) (r := a) (s := s)
        hBBle (relSkel_step_layer (a + 1)) le_sup_left
        (by
          intro n i hi hiB
          rcases hi with hi | hi
          · exact absurd hi hiB
          · exact hdimC n i hi (fun h => hiB ((relSkel_I A B _ n).symm ▸ Or.inl h)))
        (by
          rw [Subcomplex.coe_sup']
          apply subset_antisymm
          · rintro x ⟨hx1, hxk | hxC⟩
            · exact hxk
            · have : x ∈ (A : Set X) := hBC ▸ ⟨relSkel_subset hAB _ hx1, hxC⟩
              exact le_relSkel A B _ this
          · intro x hx
            exact ⟨hBB hx, Or.inl hx⟩)
      have hU : (Bk1 : Set X) ∪ ((Bk ⊔ C : Subcomplex W) : Set X) = (Bk1 : Set X) ∪ C := by
        rw [Subcomplex.coe_sup', ← union_assoc, union_eq_left.2 hBB]
      rw [Subcomplex.coe_sup'] at hlay hU
      rw [hU] at hlay
      refine PR_step (le_relSkel A B _) hBB subset_union_right
        (union_subset_union_left _ hBB) subset_union_left subset_union_left hACs ih hlay
        (by omega) ?_
      intro p hp x
      refine pi2_trivial (P := A) (Q := Bk) (SetLike.coe_subset_coe.1 (le_relSkel A B _)) ?_ _ p
        hp x
      intro n i hi hiA
      have := hdimB n i (relSkel_cells (a + 1) n i hi hiA) hiA
      omega

include hAB hAC hBC hdimB hdimC in
/-- **The range of the excision map**, `PR` form. -/
theorem PR_highCell (hr : 2 ≤ r) : PR (A : Set X) B C ((B : Set X) ∪ C) (r + s) := by
  have hACs : (A : Set X) ⊆ C := SetLike.coe_subset_coe.2 hAC
  refine PR_of_directed (ι := ℕ) (fun _ => (A : Set X)) (fun k => (relSkel A B k : Set X))
    (fun _ => (C : Set X)) (fun k => (relSkel A B k : Set X) ∪ C)
    (fun k => le_relSkel A B k) (fun _ => subset_union_right) (fun _ => subset_union_left)
    (fun _ => hACs) (fun k => relSkel_subset hAB k) (fun _ => subset_rfl)
    (fun k => union_subset_union_left _ (relSkel_subset hAB k)) (fun _ => subset_rfl)
    (relSkel_mono A B) (fun _ _ _ => subset_rfl)
    (fun _ _ h => union_subset_union_left _ (relSkel_mono A B h)) (fun _ _ _ => subset_rfl)
    ?_ ?_ (fun k => PR_relSkel_triad hAB hAC hBC hdimB hdimC hr k)
  · intro K hKc hK
    obtain ⟨N, hN⟩ := exists_relSkel_of_isCompact A B hKc (hK.trans B.subset_complex)
    exact ⟨N, fun x hx => hN ⟨hx, hK hx⟩, inter_subset_right⟩
  · intro K hKc hK
    obtain ⟨N, hN⟩ := exists_relSkel_of_isCompact A B hKc
      (hK.trans (union_subset B.subset_complex C.subset_complex))
    refine ⟨N, fun x hx => ?_, inter_subset_right⟩
    rcases hK hx with hxB | hxC
    · exact Or.inl (hN ⟨hx, hxB⟩)
    · exact Or.inr hxC

end Triad

/-- **`high-cell-relative-excision`.** Let `W` be a Hausdorff relative CW complex, `A ≤ B, C`
subcomplexes with `B ∩ C = A` and `D = B ⊔ C` their actual CW union, the cells of `B` not in `A`
of dimension `≥ r + 1`, those of `C` not in `A` of dimension `≥ s + 1`, `r, s ≥ 2`. For every
basepoint `a₀ ∈ A` the actual inclusion-induced map `e_j : π_j(B, A) → π_j(D, C)`
(`j = n + 3`, `RelHomotopyGroup.mapHom (n + 1)` of the inclusion `incl`) is an isomorphism for
`3 ≤ j < r + s` and an epimorphism for `j = r + s`. -/
theorem highCellRelativeExcision (A B C : Subcomplex W) (hAB : A ≤ B) (hAC : A ≤ C)
    (hBC : (B : Set X) ∩ C = A) {r s : ℕ} (hr : 2 ≤ r) (_hs : 2 ≤ s)
    (hdimB : ∀ n (i : cell W n), i ∈ B.I n → i ∉ A.I n → r + 1 ≤ n)
    (hdimC : ∀ n (i : cell W n), i ∈ C.I n → i ∉ A.I n → s + 1 ≤ n)
    (a₀ : X) (ha₀ : a₀ ∈ (A : Set X)) :
    (∀ n : ℕ, n + 3 < r + s → Function.Bijective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (A : Set X)) (Q := (B : Set X)) (P' := (C : Set X))
          (Q' := ((B ⊔ C : Subcomplex W) : Set X)) (SetLike.coe_subset_coe.2 hAB)
          subset_union_right subset_union_left (SetLike.coe_subset_coe.2 hAC) a₀ ha₀))) ∧
      ∀ n : ℕ, n + 3 = r + s → Function.Surjective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (A : Set X)) (Q := (B : Set X)) (P' := (C : Set X))
          (Q' := ((B ⊔ C : Subcomplex W) : Set X)) (SetLike.coe_subset_coe.2 hAB)
          subset_union_right subset_union_left (SetLike.coe_subset_coe.2 hAC) a₀ ha₀)) := by
  have E := PR_highCell hAB hAC hBC hdimB hdimC hr (SetLike.coe_subset_coe.2 hAB)
    subset_union_right subset_union_left (SetLike.coe_subset_coe.2 hAC) a₀ ha₀
  exact ⟨fun n hn => ⟨E.2 n hn, E.1 n hn.le⟩, fun n hn => E.1 n hn.le⟩

/-- The absolute case: subcomplexes of a Hausdorff CW complex (`CWComplex W`). -/
theorem highCellRelativeExcision_cw {W : Set X} [CWComplex W] (A B C : Subcomplex W)
    (hAB : A ≤ B) (hAC : A ≤ C) (hBC : (B : Set X) ∩ C = A) {r s : ℕ} (hr : 2 ≤ r)
    (hs : 2 ≤ s) (hdimB : ∀ n (i : cell W n), i ∈ B.I n → i ∉ A.I n → r + 1 ≤ n)
    (hdimC : ∀ n (i : cell W n), i ∈ C.I n → i ∉ A.I n → s + 1 ≤ n)
    (a₀ : X) (ha₀ : a₀ ∈ (A : Set X)) :
    (∀ n : ℕ, n + 3 < r + s → Function.Bijective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (A : Set X)) (Q := (B : Set X)) (P' := (C : Set X))
          (Q' := ((B ⊔ C : Subcomplex W) : Set X)) (SetLike.coe_subset_coe.2 hAB)
          subset_union_right subset_union_left (SetLike.coe_subset_coe.2 hAC) a₀ ha₀))) ∧
      ∀ n : ℕ, n + 3 = r + s → Function.Surjective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (A : Set X)) (Q := (B : Set X)) (P' := (C : Set X))
          (Q' := ((B ⊔ C : Subcomplex W) : Set X)) (SetLike.coe_subset_coe.2 hAB)
          subset_union_right subset_union_left (SetLike.coe_subset_coe.2 hAC) a₀ ha₀)) :=
  highCellRelativeExcision A B C hAB hAC hBC hr hs hdimB hdimC a₀ ha₀

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
