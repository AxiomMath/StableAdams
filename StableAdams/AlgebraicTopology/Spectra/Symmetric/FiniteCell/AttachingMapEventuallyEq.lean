module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace FiniteLifts
attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ SymmetricSpectrum} {c : Cocone D} (hc : IsColimit c)

local instance : IsCardinalFiltered J Cardinal.aleph0.{0} :=
  (isCardinalFiltered_aleph0_iff J).2 inferInstance

include hc

theorem attaching_equal_later {I : Type} [Finite I] (p : I → ℕ × ℕ) {j : J}
    (a b : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ D.obj j)
    (h : ∀ i, a i ≫ c.ι.app j = b i ≫ c.ι.app j) :
    ∃ (k : J) (u : j ⟶ k), ∀ i, a i ≫ D.map u = b i ≫ D.map u := by
  classical
  have H i : ∃ (k : J) (u : j ⟶ k), a i ≫ D.map u = b i ≫ D.map u := by
    have : IsFinitelyPresentable.{0} ((Arrow.mk (arrI (p i))).left) :=
      (genI_isFinitelyPresentable (MorphismProperty.ofHoms.mk (p i))).1
    exact IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0 hc (a i) (b i) (h i)
  let k i := (H i).choose
  let u i := (H i).choose_spec.choose
  have hu i : a i ≫ D.map (u i) = b i ≫ D.map (u i) := (H i).choose_spec.choose_spec
  obtain ⟨l, v, w, hv⟩ := IsCardinalFiltered.wideSpan (κ := Cardinal.aleph0.{0}) u
    (hasCardinalLT_of_finite I _ (by rfl))
  refine ⟨l, w, fun i => ?_⟩
  rw [← hv i, D.map_comp, ← Category.assoc, hu i, Category.assoc]

end FiniteLifts
end StableAdams.FiniteCellSpectra
