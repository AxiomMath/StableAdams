module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

@[expose] public section

/-!
# A face criterion for trivial fibrations of simplicial sets

`rlp_I_of_faces`: a map `p : X ⟶ Y` has the right lifting property against every boundary
inclusion `∂Δ[n] ⟶ Δ[n]` (Mathlib `modelCategoryQuillen.I`) as soon as it is surjective on
vertices and, for every `(n+1)`-simplex `y` of `Y` and every map `t : ∂Δ[n+1] ⟶ X` whose faces lie
over the faces of `y`, there is an `(n+1)`-simplex of `X` over `y` with exactly those faces.
-/

universe u

open CategoryTheory Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace LiftCrit

/-- The faces of a boundary map. -/
abbrev bface {K : SSet.{u}} {n : ℕ} (t : (∂Δ[n + 1] : SSet.{u}) ⟶ K) (i : Fin (n + 2)) : K _⦋n⦌ :=
  SSet.yonedaEquiv (boundary.ι i ≫ t)

/-- **The face criterion.** -/
theorem rlp_I_of_faces {K L : SSet.{u}} (p : K ⟶ L)
    (h0 : ∀ y : L _⦋0⦌, ∃ x, p.app _ x = y)
    (h : ∀ (n : ℕ) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ K) (y : L _⦋n + 1⦌),
      (∀ i, p.app _ (bface t i) = L.δ i y) →
      ∃ x : K _⦋n + 1⦌, p.app _ x = y ∧ ∀ i, K.δ i x = bface t i) :
    modelCategoryQuillen.I.rlp p := by
  intro A₁ B₁ i₁ hi
  obtain ⟨n⟩ := hi
  constructor
  intro t b sq
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := h0 (SSet.yonedaEquiv b)
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm x, fac_left := boundary.hom_ext₀, fac_right := ?_ }⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  | succ n =>
    have hfaces : ∀ i, p.app _ (bface t i) = L.δ i (SSet.yonedaEquiv b) := by
      intro i
      change SSet.yonedaEquiv ((boundary.ι i ≫ t) ≫ p) = _
      rw [Category.assoc, sq.w, ← Category.assoc, boundary.ι_ι]
      conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv b]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    obtain ⟨x, hx, hxf⟩ := h n t (SSet.yonedaEquiv b) hfaces
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm x, fac_left := ?_, fac_right := ?_ }⟩⟩
    · refine boundary.hom_ext fun i => ?_
      rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, hxf i,
        Equiv.symm_apply_apply]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]

end LiftCrit

end StableAdams.EtaleHomotopyType
