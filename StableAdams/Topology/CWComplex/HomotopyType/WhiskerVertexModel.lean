module

public import StableAdams.Topology.CWComplex.Attachment.DiskAttachment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# A CW complex as a CW complex on its own subtype

* `subtypeCW C`: a CW complex `C ⊆ Z` (Hausdorff `Z`) as a CW complex on the whole subtype `C`,
  with the same cells; the characteristic maps `subMap C n i` are those of `C`, corestricted to
  `C` (`subMap_val`).
* `wv k`: the vertex of a `0`-cell `k` of a CW complex on a whole space `W`.
-/

open Set Metric Topology unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWCat
  StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWHEP.Whisker

/-! ### A CW complex in an ambient space as a CW complex on its whole subtype -/

section Subtype

variable {Z : Type u} [TopologicalSpace Z] (C : Set Z) [CWComplex C]

/-- The characteristic map of a cell of `C`, as a partial equivalence into the subtype `C`,
extended outside the closed ball by clamping. -/
def subMap (n : ℕ) (i : Topology.CWComplex.cell C n) : PartialEquiv (Fin n → ℝ) C where
  toFun y := ⟨Topology.CWComplex.map n i (clampBall y),
    RelCWComplex.closedCell_subset_complex (C := C) n i ⟨_, (clampBall y).2, rfl⟩⟩
  invFun z := (Topology.CWComplex.map n i).symm z
  source := ball 0 1
  target := Subtype.val ⁻¹' (Topology.CWComplex.map n i).target
  map_source' y hy := by
    rw [mem_preimage]
    change Topology.CWComplex.map n i (clampBall y : Fin n → ℝ) ∈ (Topology.CWComplex.map n i).target
    rw [clampBall_of_mem (ball_subset_closedBall hy)]
    exact (Topology.CWComplex.map n i).map_source (by rw [Topology.CWComplex.source_eq]; exact hy)
  map_target' z hz := by
    have := (Topology.CWComplex.map n i).map_target hz
    rwa [Topology.CWComplex.source_eq] at this
  left_inv' y hy := by
    change (Topology.CWComplex.map n i).symm (Topology.CWComplex.map n i (clampBall y : Fin n → ℝ)) = y
    rw [clampBall_of_mem (ball_subset_closedBall hy)]
    exact (Topology.CWComplex.map n i).left_inv (by rw [Topology.CWComplex.source_eq]; exact hy)
  right_inv' z hz := by
    have hb : (Topology.CWComplex.map n i).symm z ∈ ball (0 : Fin n → ℝ) 1 := by
      have := (Topology.CWComplex.map n i).map_target hz
      rwa [Topology.CWComplex.source_eq] at this
    apply Subtype.ext
    change Topology.CWComplex.map n i (clampBall ((Topology.CWComplex.map n i).symm z) : Fin n → ℝ) = z
    rw [clampBall_of_mem (ball_subset_closedBall hb)]
    exact (Topology.CWComplex.map n i).right_inv hz

theorem subMap_val (n : ℕ) (i : Topology.CWComplex.cell C n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    ((subMap C n i y : C) : Z) = Topology.CWComplex.map n i y := by
  change Topology.CWComplex.map n i (clampBall y : Fin n → ℝ) = _
  rw [clampBall_of_mem hy]

theorem image_subMap (n : ℕ) (i : Topology.CWComplex.cell C n) {s : Set (Fin n → ℝ)}
    (hs : s ⊆ closedBall (0 : Fin n → ℝ) 1) :
    Subtype.val '' (subMap C n i '' s) = Topology.CWComplex.map n i '' s := by
  rw [image_image]
  exact image_congr fun y hy => subMap_val C n i (hs hy)

variable [T2Space Z]

/-- **The CW structure of `C` on the whole subtype `C`**: the same cells, with characteristic maps
corestricted to `C`. -/
@[instance_reducible]
def subtypeCW : CWComplex (univ : Set C) where
  cell := Topology.CWComplex.cell C
  map := subMap C
  source_eq _ _ := rfl
  continuousOn n i := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (Topology.CWComplex.continuousOn n i).comp_continuous
      (continuous_subtype_val.comp continuous_clampBall) fun y => (clampBall y).2
  continuousOn_symm n i :=
    (Topology.CWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn fun _ hz => hz
  pairwiseDisjoint' := by
    intro a _ b _ hab
    have h := Topology.CWComplex.pairwiseDisjoint' (C := C) (mem_univ a) (mem_univ b) hab
    simp only [Function.onFun] at h ⊢
    rw [← image_subMap C a.1 a.2 ball_subset_closedBall,
      ← image_subMap C b.1 b.2 ball_subset_closedBall] at h
    exact (disjoint_image_iff Subtype.val_injective).1 h
  mapsTo' n i := by
    obtain ⟨Is, hIs⟩ := Topology.CWComplex.mapsTo' (C := C) n i
    refine ⟨Is, fun y hy => ?_⟩
    have h := hIs hy
    simp only [mem_iUnion] at h ⊢
    obtain ⟨m, hm, j, hj, z, hz, hzy⟩ := h
    refine ⟨m, hm, j, hj, z, hz, Subtype.ext ?_⟩
    rw [subMap_val C m j hz, subMap_val C n i (sphere_subset_closedBall hy), hzy]
  closed' A _ hA := by
    have hC : IsClosed C := RelCWComplex.isClosed (C := C)
    rw [hC.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
    refine Topology.CWComplex.closed' (C := C) _ (Subtype.coe_image_subset C A) fun n j => ?_
    rw [← image_subMap C n j subset_rfl, ← image_inter Subtype.val_injective]
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap _ (hA n j)
  union' := by
    apply Subtype.val_injective.image_injective
    simp_rw [image_iUnion]
    rw [image_univ, Subtype.range_coe]
    simp_rw [image_subMap C _ _ subset_rfl]
    exact Topology.CWComplex.union' (C := C)

end Subtype

/-! ### The vertex of a zero-cell -/

section Whisker

set_option linter.unusedSectionVars false

variable {W : Type u} [TopologicalSpace W] [T2Space W] [Topology.CWComplex (univ : Set W)]
  (k : Topology.CWComplex.cell (univ : Set W) 0)

/-- The vertex `w₀` at which the whisker is attached. -/
abbrev wv : W := Topology.CWComplex.map 0 k ![]

/-- Dimension function of the new `0`-cell. -/
abbrev n0 : PUnit.{u + 1} → ℕ := fun _ => 0

/-- Dimension function of the new `1`-cell. -/
abbrev n1 : PUnit.{u + 1} → ℕ := fun _ => 1

variable {X : Type u} [TopologicalSpace X] (g : C(W, X)) {x₀ : X} (ρ : Path (g (wv k)) x₀)

end Whisker

end StableAdams.ArithmeticFractureSquare.CWHEP.Whisker
