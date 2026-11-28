module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.UnitCounitNaturality
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Pushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free cells of comma rectification: boundaries and left horns

A simplex outside `∂Δ[n]` is surjective, and a simplex outside `Λ^i[n]` hits every vertex but possibly `i`; for
`i < n` both contain the last vertex `n`. So the boundary image `L_B ∂Δ[n]_σ → L_B Δ[n]_σ` is the pushout of the
single free cell `F_{σ(n)} ∂Δ[n] → F_{σ(n)} Δ[n]`, and for `i < n` the left-horn image is the pushout of
`F_{σ(n)} Λ^i[n] → F_{σ(n)} Δ[n]` (including degenerate base simplices `σ`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B]

/-- A simplex whose image contains the last vertex has last vertex `n`. -/
lemma last_of_mem_range {n m : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋m⦌) (h : Fin.last n ∈ Set.range θ) :
    (stdSimplex.objEquiv θ).toOrderHom (Fin.last m) = Fin.last n := by
  obtain ⟨t, ht⟩ := h
  refine le_antisymm (Fin.le_last _) ?_
  have : (stdSimplex.objEquiv θ).toOrderHom t = Fin.last n := ht
  rw [← this]
  exact (stdSimplex.objEquiv θ).toOrderHom.monotone (Fin.le_last t)

lemma boundary_hK {n m : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋m⦌) (h : θ ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    (stdSimplex.objEquiv θ).toOrderHom (Fin.last m) = Fin.last n := by
  rw [mem_boundary_iff_notMem_range] at h
  push_neg at h
  exact last_of_mem_range θ (h _)

variable {n : ℕ} (c : ComposableArrows B n)

/-- **The boundary image is one free cell.** `L_B ∂Δ[n]_σ → L_B Δ[n]_σ` is the pushout of
`F_{σ(n)} ∂Δ[n] → F_{σ(n)} Δ[n]` (for `n = 0` the boundary is empty). -/
theorem boundary_isPushout :
    IsPushout (cell c (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
      (FbMap (c.obj (Fin.last n)) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) (LBnat (∂Δ[n]).ι rfl) (cellΔ c) :=
  cell_isPushout c _ fun θ h => boundary_hK θ h

end CommaRect

end StableAdams.SectionedFibrationClassification
