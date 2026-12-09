module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FinitelyPresentable
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

@[expose] public section

/-!
# Finite pointed simplicial sets
-/

open CategoryTheory MonoidalCategory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The pointed simplicial sets with finite underlying simplicial set. -/
abbrev PFin (X : PointedSSet.{0}) : Prop := X.right.Finite

instance plus_finite (L : SSet.{0}) [L.Finite] : PFin (plus.obj L) :=
  inferInstanceAs (Δ[0] ⨿ L : SSet.{0}).Finite

instance circle_finite : PFin PointedSSet.circle := by
  change SSet.S1.Finite
  exact SSet.finite_of_isColimit (colimit.isColimit _) (fun j => by
    rcases j with _ | _ <;> dsimp <;> infer_instance)

instance smash_finite (X Y : PointedSSet.{0}) [hX : PFin X] [hY : PFin Y] : PFin (X ⊗ Y) := by
  have := hX; have := hY
  change (X ⊗ Y).right.Finite
  exact SSet.finite_of_isColimit (PointedSSet.isPushout_smashProj (X := X) (Y := Y)).isColimit
    (fun j => by rcases j with _ | _ | _ <;> dsimp <;> infer_instance)

instance unit_hasDimensionLT : (𝟙_ PointedSSet.{0}).right.HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    have hx : x = (𝟙_ PointedSSet.{0}).right.σ 0 x := rfl
    rw [hx]
    exact SSet.σ_mem_degenerate _ 0 _

instance unit_finite : PFin (𝟙_ PointedSSet.{0}) := by
  change (𝟙_ PointedSSet.{0}).right.Finite
  refine SSet.finite_of_hasDimensionLT _ 1 fun i hi => ?_
  obtain rfl : i = 0 := by lia
  have : Finite ((𝟙_ PointedSSet.{0}).right _⦋0⦌) := inferInstanceAs (Finite (Option PUnit))
  infer_instance

/-- Finite pointed simplicial sets are finitely presentable. -/
theorem pfin_isFinitelyPresentable (X : PointedSSet.{0}) [PFin X] :
    IsFinitelyPresentable.{0} X :=
  pointed_isFinitelyPresentable X

end StableAdams.SectionedFibrationClassification.SymSp
