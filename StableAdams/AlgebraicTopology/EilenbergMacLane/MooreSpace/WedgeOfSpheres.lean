module

public import StableAdams.Topology.CWComplex.Attachment.DiskAttachment
public import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton

@[expose] public section

/-!
# Wedges of spheres as disk attachments to a point

Start with
one vertex and attach `n`-disks by constant boundary maps, one for every `a ∈ A`, obtaining
`W = ⋁_{a ∈ A} Sⁿ`. Every lower skeleton below `n` is the point.

* `mem_skeletonLT_diskAttachCW`: the skeleta of the CW structure `diskAttachCW` of an actual disk
  attachment, in terms of the skeleta of the base and the new open cells;
* `Wedge A d`: the actual quotient `pt ∪ ⊔_{a ∈ A} D^d` with constant attaching maps, with the
  CW structure `wedgeCW` (one `0`-cell and one `d`-cell for every `a`), and its skeleta;
* `subsingleton_homotopyGroup_of_skeletonLT`: a Hausdorff CW complex whose
  `k`-skeleton (`skeletonLT · (k + 1)`) is a point is `k`-connected at that point.
-/

open Topology Set Metric StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat RelCWComplex
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.AbelianPresentation

/-! ### Skeleta of disk attachments -/

section Skeleta

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
  {ι : Type u} {n : ι → ℕ} (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, W))
  (ha : ∀ i, range (a i) ⊆ (skeletonLT (univ : Set W) (n i : ℕ∞) : Set W))

include ha in
/-- **The skeleta of a disk attachment**: a point lies in `skeletonLT · k` of `W ∪_a ⊔ D^{n_i}`
exactly when it is the image of a point of `skeletonLT · k` of `W` or lies in the open cell of a
new disk of dimension `< k`. -/
theorem mem_skeletonLT_diskAttachCW (k : ℕ∞) (p : DiskAttach n a) :
    letI := diskAttachCW a ha
    p ∈ (skeletonLT (univ : Set (DiskAttach n a)) k : Set (DiskAttach n a)) ↔
      (∃ y ∈ (skeletonLT (univ : Set W) k : Set W), p = diskBase a y) ∨
        ∃ i, (n i : ℕ∞) < k ∧ p ∈ newFun a i '' ball 0 1 := by
  let _ := diskAttachCW a ha
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, c, hc⟩
    rcases c with j | ⟨i, hi⟩
    · obtain ⟨y, hy, rfl⟩ := hc
      refine Or.inl ⟨map m j y, ?_, rfl⟩
      rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
      exact ⟨m, hm, j, y, hy, rfl⟩
    · subst hi
      exact Or.inr ⟨i, hm, hc⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨i, hi, hp⟩)
    · rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at hy
      obtain ⟨m, hm, j, z, hz, rfl⟩ := hy
      exact ⟨m, hm, .inl j, z, hz, rfl⟩
    · exact ⟨n i, hi, .inr ⟨i, rfl⟩, hp⟩

end Skeleta

/-! ### Connectivity from a point skeleton -/

section Connectivity

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- **A CW complex whose `k`-skeleton is a point is `k`-connected there** (Hatcher, Corollary
4.12, through Tau Ceti's `surjective_homotopyGroupMap_skeletonLT`): `π_j(X, x₀)` is trivial for
`j ≤ k`, including `j = 0`. -/
theorem subsingleton_homotopyGroup_of_skeletonLT {x₀ : X} {k : ℕ}
    (hsk : ∀ p : X, p ∈ (skeletonLT (univ : Set X) ((k : ℕ∞) + 1) : Set X) ↔ p = x₀)
    (j : ℕ) (hj : j ≤ k) : Subsingleton (HomotopyGroup (Fin j) X x₀) := by
  have hA : (skeletonLT (univ : Set X) ((k : ℕ∞) + 1) : Set X) = {x₀} := Set.ext hsk
  have hAC : ({x₀} : Set X) ⊆ univ := subset_univ _
  have hs := TauCeti.surjective_homotopyGroupMap_skeletonLT (C := (univ : Set X))
    (N := Fin j) (n := k) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hj) hA hAC
    ⟨x₀, rfl⟩
  have h1 : Subsingleton (HomotopyGroup (Fin j) (univ : Set X) ⟨x₀, trivial⟩) :=
    hs.subsingleton
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin j)
    (Homeomorph.Set.univ X).toHomotopyEquiv ⟨x₀, trivial⟩).symm.subsingleton

end Connectivity

/-! ### The point and the wedge -/

/-- The one-point space. -/
abbrev Pt : Type u := PUnit.{u + 1}

theorem mem_skeletonLT_pt {k : ℕ∞} (hk : 1 ≤ k) (p : Pt.{u}) :
    p ∈ (skeletonLT (univ : Set Pt.{u}) k : Set Pt.{u}) := by
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  refine ⟨0, lt_of_lt_of_le (by norm_num) hk, ⟨PUnit.unit, trivial⟩, ![], by simp, ?_⟩
  rfl

variable (A : Type u) (d : ℕ)

/-- The constant attaching maps `S^{d-1} → pt`. -/
def ptMaps : ∀ _ : A, C(sphere (0 : Fin d → ℝ) 1, Pt.{u}) :=
  fun _ => ContinuousMap.const _ PUnit.unit

theorem range_ptMaps_subset (a : A) :
    range (ptMaps A d a) ⊆ (skeletonLT (univ : Set Pt.{u}) (d : ℕ∞) : Set Pt.{u}) := by
  rintro _ ⟨z, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := z.2
    rw [mem_sphere, Subsingleton.elim (z : Fin 0 → ℝ) 0, dist_self] at this
    exact absurd this zero_ne_one
  · exact mem_skeletonLT_pt (by exact_mod_cast hd) _

/-- **The wedge `⋁_{a ∈ A} S^d`**, as the actual quotient `pt ∪ ⊔_{a ∈ A} D^d` with constant
attaching maps. -/
abbrev Wedge : Type u := DiskAttach (fun _ : A => d) (ptMaps A d)

/-- The CW structure of the wedge: one `0`-cell and one `d`-cell for every `a ∈ A`. -/
instance wedgeCW : CWComplex (univ : Set (Wedge A d)) :=
  diskAttachCW (ptMaps A d) (range_ptMaps_subset A d)

/-- The wedge point. -/
def wedgePt : Wedge A d := diskBase (ptMaps A d) PUnit.unit

/-- The characteristic map of the disk labelled `a`. -/
abbrev wedgeCell (a : A) : C(closedBall (0 : Fin d → ℝ) 1, Wedge A d) :=
  diskCell (ptMaps A d) a

theorem wedgeCell_of_norm_eq_one (a : A) (b : closedBall (0 : Fin d → ℝ) 1)
    (hb : ‖(b : Fin d → ℝ)‖ = 1) : wedgeCell A d a b = wedgePt A d :=
  diskCell_of_norm_eq_one (n := fun _ : A => d) (ptMaps A d) a b hb

variable {A d}

theorem eq_wedgePt_of_base (y : Pt.{u}) : diskBase (ptMaps A d) y = wedgePt A d := rfl

/-- The skeleta of the wedge below `d + 1` are the wedge point. -/
theorem mem_skeletonLT_wedge {k : ℕ∞} (hk1 : 1 ≤ k) (hkd : k ≤ d) (p : Wedge A d) :
    p ∈ (skeletonLT (univ : Set (Wedge A d)) k : Set (Wedge A d)) ↔ p = wedgePt A d := by
  rw [mem_skeletonLT_diskAttachCW (ptMaps A d) (range_ptMaps_subset A d) k p]
  constructor
  · rintro (⟨y, -, rfl⟩ | ⟨i, hi, -⟩)
    · rfl
    · exact absurd (lt_of_lt_of_le hi hkd) (lt_irrefl _)
  · rintro rfl
    exact Or.inl ⟨PUnit.unit, mem_skeletonLT_pt hk1 _, rfl⟩

/-- The `d`-skeleton of the wedge is everything. -/
theorem mem_skeletonLT_wedge_succ (p : Wedge A d) :
    p ∈ (skeletonLT (univ : Set (Wedge A d)) ((d : ℕ∞) + 1) : Set (Wedge A d)) := by
  rw [mem_skeletonLT_diskAttachCW (ptMaps A d) (range_ptMaps_subset A d) _ p]
  rcases disk_cases (ptMaps A d) p with ⟨x, rfl⟩ | ⟨i, b, hb, rfl⟩
  · exact Or.inl ⟨x, mem_skeletonLT_pt (by simp) _, rfl⟩
  · refine Or.inr ⟨i, by exact_mod_cast Nat.lt_succ_self d, b, mem_ball_zero_iff.2 hb, ?_⟩
    change diskCell (ptMaps A d) i (clampBall (b : Fin d → ℝ)) = _
    rw [clampBall_val]

/-- **The wedge is `(d - 1)`-connected**: `π_j(⋁ S^d, *)` is trivial for `j < d`. -/
theorem subsingleton_homotopyGroup_wedge (j : ℕ) (hj : j < d) :
    Subsingleton (HomotopyGroup (Fin j) (Wedge A d) (wedgePt A d)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  exact subsingleton_homotopyGroup_of_skeletonLT (k := k)
    (fun p => mem_skeletonLT_wedge (by simp) (by simp) p) j (by omega)

end StableAdams.ArithmeticFractureSquare.AbelianPresentation
