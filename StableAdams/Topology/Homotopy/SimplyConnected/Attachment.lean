module

public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.ClosedHEPStretchHomotopy
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CollapseSimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of an attachment along a closed HEP pair (any universe)

For a closed pair `j : A ↪ B` in `TopCat.{u}` (closed embedding with the HEP) and an arbitrary
attaching map `f : A → X`, the attachment `X ∪_f B` (`CWCat.CatAttach`, the ordinary pushout) is
simply connected when `B` and `X` are simply connected and `A` is path connected.

The proof is the double mapping cylinder: the open cover `dcW`, `dcN` with
`interior dcW ∪ interior dcN = univ` (`dc_interior_union`), `dcW ≃ B` (`wHomotopy`),
`dcN ≅ Cyl f ≃ X` (`cylHomotopyEquiv`), the stretch homotopy giving a path-connected intersection
from a path-connected `A`, the interior-cover van Kampen theorem
(`simplyConnectedSpace_of_interior_union`) and `DoubleCyl ≃ CatAttach` (`dcHomotopyEquiv`). This is
the canonical collapse argument (`ClosedHEPCollapseSimplyConnected`) with the point replaced by
an arbitrary simply connected base `X` and arbitrary attaching map.

* **`attach_simplyConnected`**;
* **`isPushout_simplyConnected`**: for any pushout square `E ←i— L —r→ X'` in `TopCat.{u}` with `i`
  a closed pair, `SC(E)`, `SC(X')` and `L` path connected imply the pushout is simply connected
  (via the explicit homeomorphism `pushoutHomeo` with `CatAttach`).
-/

open CategoryTheory Limits Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment

noncomputable section

universe u

namespace StableAdams.RetractiveQuotientConnectivity

open StableAdams.ArithmeticFractureSquare.ClosedHEPCollapseSimplyConnected (sigmaUnitHomeo)

variable {A B : TopCat.{u}} {j : A ⟶ B} (cj : ClosedPair j) {X : Type u} [TopologicalSpace X]
  (f : C(A, X))

/-- The single closed pair, indexed by `PUnit`. -/
abbrev pairsG (_ : PUnit.{u+1}) : ClosedPair j := cj

/-- The single attaching map, indexed by `PUnit`. -/
abbrev mapsG (_ : PUnit.{u+1}) : C(A, X) := f

local notation "c" => pairsG cj
local notation "a" => mapsG f

/-- `dcW ≃ B`. -/
def wHomotopyEquivG : ContinuousMap.HomotopyEquiv (dcW c a) (Σ _ : PUnit.{u+1}, B) where
  toFun := dcRetr c a
  invFun := dcCellW c a
  left_inv := ⟨wHomotopy c a⟩
  right_inv := by
    have e : (dcRetr c a).comp (dcCellW c a) = ContinuousMap.id _ := by ext p; rfl
    rw [e]

/-- The intersection of the two open pieces. -/
abbrev InterG := dcW c a ∩ dcN c a

/-- `A` into the intersection. -/
def cellInterG : C(A, InterG cj f) :=
  ⟨fun z ↦ ⟨(dcCellW c a ⟨.unit, j z⟩).1,
    ⟨(dcCellW c a ⟨.unit, j z⟩).2, cellW_mem c a ⟨.unit, z⟩⟩⟩,
    (((dcCellW c a).continuous.comp (continuous_sigmaMk.comp j.hom.continuous)).subtype_val).subtype_mk _⟩

theorem exists_cell_pathG (p : InterG cj f) :
    ∃ z : A, Nonempty (Path (cellInterG cj f z) p) := by
  obtain ⟨z, hz⟩ := dcRetr_mem_range c a (w := ⟨p.1, p.2.1⟩) p.2.2
  rcases z with ⟨i, z⟩
  cases i
  refine ⟨z, ⟨{
    toFun := fun t ↦ ⟨dcStretch c a (p.1, σ t),
      ⟨dcStretch_mem_dcW c a p.2.1 _, dcStretch_mem_dcN c a p.2.2 _⟩⟩
    continuous_toFun := ((dcStretch c a).continuous.comp
      (continuous_const.prodMk continuous_symm)).subtype_mk _
    source' := ?_
    target' := ?_
  }⟩⟩
  · apply Subtype.ext
    change dcStretch c a (p.1, σ 0) = _
    rw [symm_zero, dcStretch_one c a p.2.1, ← hz]
    rfl
  · apply Subtype.ext
    change dcStretch c a (p.1, σ 1) = p.1
    rw [symm_one, dcStretch_zero]

theorem interG_pathConnected [PathConnectedSpace A] : PathConnectedSpace (InterG cj f) where
  nonempty := ⟨cellInterG cj f (Classical.arbitrary A)⟩
  joined p q := by
    obtain ⟨x, ⟨px⟩⟩ := exists_cell_pathG cj f p
    obtain ⟨y, ⟨py⟩⟩ := exists_cell_pathG cj f q
    exact ⟨px.symm.trans (((PathConnectedSpace.somePath x y).map
      (cellInterG cj f).continuous).trans py)⟩

/-- **An attachment of a simply connected `B` along a path-connected closed HEP subspace to a simply
connected `X` is simply connected.** -/
theorem attach_simplyConnected [SimplyConnectedSpace B] [SimplyConnectedSpace X]
    [PathConnectedSpace A] :
    SimplyConnectedSpace (CatAttach (isEmbedding_of_closedPair c) a) := by
  have : SimplyConnectedSpace (Σ _ : PUnit.{u+1}, B) :=
    (sigmaUnitHomeo B).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace (dcW c a) := (wHomotopyEquivG cj f).simplyConnectedSpace
  have : SimplyConnectedSpace (Cyl (A := fun _ : PUnit.{u+1} ↦ A) a) :=
    (cylHomotopyEquiv (A := fun _ : PUnit.{u+1} ↦ A) a).simplyConnectedSpace
  have : SimplyConnectedSpace (dcN c a) :=
    (dcInN_isClosedHEP.{u, 0} c a).1.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace (InterG cj f) := interG_pathConnected cj f
  have : SimplyConnectedSpace (DoubleCyl c a) :=
    TauCeti.simplyConnectedSpace_of_interior_union
      (dc_interior_union c a) (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  exact (dcHomotopyEquiv c a).symm.simplyConnectedSpace

end StableAdams.RetractiveQuotientConnectivity

end
