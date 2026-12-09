module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.PrefixSlice
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseTriangleFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

/-- A `p`-coCartesian edge over `f` followed by an equivalence over an identity has a
`p`-coCartesian composite over the same `f`. -/
theorem exists_coCart_comp_equiv {E : SSet.{u}} [E.Quasicategory] {C : Type u} [SmallCategory C]
    (p : E ⟶ nerve C) [InnerFibration p] {c d : C} (f : c ⟶ d) {z x y : E _⦋0⦌}
    (a : E.Edge z x) (ha : IsCoCartesian p (SSet.yonedaEquiv.symm a.edge))
    (haf : p.app _ a.edge = ComposableArrows.mk₁ f)
    (b : E.Edge x y) (hb : IsEquivEdge b) (hbv : p.app _ b.edge = ComposableArrows.mk₁ (𝟙 d)) :
    ∃ e : E.Edge z y, p.app _ e.edge = ComposableArrows.mk₁ f ∧
      IsCoCartesian p (SSet.yonedaEquiv.symm e.edge) := by
  haveI : IsIso (cls b) := hb
  obtain ⟨g, hg⟩ := cls_surjective (inv (cls b))
  have hbC := isCoCartesian_of_cls_iso p b g (by rw [hg, IsIso.hom_inv_id])
    (by rw [hg, IsIso.inv_hom_id])
  obtain ⟨e, he, -, heC⟩ := exists_tri_coCart p a b (ComposableArrows.mk₂ f (𝟙 d))
    (by rw [nerve.δ₂_mk₂_eq, haf]) (by rw [nerve.δ₀_mk₂_eq, hbv]) ha hbC
  refine ⟨e, ?_, heC⟩
  rw [he, nerve.δ₁_mk₂_eq, Category.comp_id]

end StableAdams.PicardFundamentalGroup
