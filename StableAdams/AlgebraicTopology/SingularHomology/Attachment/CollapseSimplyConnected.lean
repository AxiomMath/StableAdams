module

public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CollapseHomology
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClosedHEPCollapseSimplyConnected

def sigmaUnitHomeo (Y : Type u) [TopologicalSpace Y] : (Σ _ : PUnit.{u+1}, Y) ≃ₜ Y where
  toFun p := p.2
  invFun y := ⟨.unit, y⟩
  left_inv p := by rcases p with ⟨i, y⟩; cases i; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ ↦ continuous_id
  continuous_invFun := @continuous_sigmaMk PUnit.{u+1} (fun _ ↦ Y) (fun _ ↦ inferInstance) .unit

variable {B : Type u} [TopologicalSpace B] {A : Set B} (hA : IsClosedHEP.{u} A)

local notation "c" => ClosedHEPCollapseHomology.pairs hA
local notation "a" => ClosedHEPCollapseHomology.pointMaps (A := A)

def wHomotopyEquiv : ContinuousMap.HomotopyEquiv (dcW c a) (Σ _ : PUnit.{u+1}, B) where
  toFun := dcRetr c a
  invFun := dcCellW c a
  left_inv := ⟨wHomotopy c a⟩
  right_inv := by
    have e : (dcRetr c a).comp (dcCellW c a) = ContinuousMap.id _ := by ext p; rfl
    rw [e]

abbrev Intersection := dcW c a ∩ dcN c a

def cellIntersection : C(A, Intersection hA) :=
  ⟨fun z ↦ ⟨(dcCellW c a ⟨.unit, z.1⟩).1,
    ⟨(dcCellW c a ⟨.unit, z.1⟩).2, cellW_mem c a ⟨.unit, z⟩⟩⟩,
    (((dcCellW c a).continuous.comp (continuous_sigmaMk.comp continuous_subtype_val)).subtype_val).subtype_mk _⟩

theorem exists_cell_path (p : Intersection hA) :
    ∃ z : A, Nonempty (Path (cellIntersection hA z) p) := by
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

theorem intersection_pathConnected [PathConnectedSpace A] :
    PathConnectedSpace (Intersection hA) where
  nonempty := ⟨cellIntersection hA (Classical.arbitrary A)⟩
  joined p q := by
    obtain ⟨x, ⟨px⟩⟩ := exists_cell_path hA p
    obtain ⟨y, ⟨py⟩⟩ := exists_cell_path hA q
    exact ⟨px.symm.trans (((PathConnectedSpace.somePath x y).map
      (cellIntersection hA).continuous).trans py)⟩

theorem attachment_simplyConnected [SimplyConnectedSpace B] [PathConnectedSpace A] :
    SimplyConnectedSpace (ClosedHEPCollapseHomology.Attachment hA) := by
  have : SimplyConnectedSpace (Σ _ : PUnit.{u+1}, B) :=
    (sigmaUnitHomeo B).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace (dcW c a) := (wHomotopyEquiv hA).simplyConnectedSpace
  have : SimplyConnectedSpace (Cyl (A := fun _ : PUnit.{u+1} ↦ TopCat.of A) a) :=
    (cylHomotopyEquiv (A := fun _ : PUnit.{u+1} ↦ TopCat.of A) a).simplyConnectedSpace
  have : SimplyConnectedSpace (dcN c a) :=
    (dcInN_isClosedHEP.{u, 0} c a).1.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace (Intersection hA) := intersection_pathConnected hA
  have : SimplyConnectedSpace (DoubleCyl c a) :=
    TauCeti.simplyConnectedSpace_of_interior_union
      (dc_interior_union c a) (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  exact (dcHomotopyEquiv c a).symm.simplyConnectedSpace

include hA in
theorem collapse_simplyConnected {Q : Type u} [TopologicalSpace Q]
    (q : C(B, Q)) (a₀ : A) (hq : IsQuotientMap q)
    (heq : ∀ b b', q b = q b' ↔ b = b' ∨ b ∈ A ∧ b' ∈ A)
    [SimplyConnectedSpace B] [PathConnectedSpace A] : SimplyConnectedSpace Q := by
  have := attachment_simplyConnected hA
  exact (ClosedHEPCollapseHomology.modelHomeo hA q a₀ hq heq).symm.toHomotopyEquiv.simplyConnectedSpace

end StableAdams.ArithmeticFractureSquare.ClosedHEPCollapseSimplyConnected
