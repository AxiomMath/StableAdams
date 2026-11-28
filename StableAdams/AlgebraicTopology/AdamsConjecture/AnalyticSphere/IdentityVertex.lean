module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The identity vertex of the analytic zero support

The empty sphere-coordinate product has one simplex in every degree.
Its literal sphere insertion selects the identity vertex of the
uncollapsed analytic section, and Adams fixes that vertex.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {n : ℕ} (J : Fin n → ℕ)

private def emptyProductTuple (s : SimplexCategoryᵒᵖ) : (anSphXG fixedSN J ∅).obj s :=
  fun i => Fin.elim0 i

private theorem emptyProductSimplex_subsingleton (s : SimplexCategoryᵒᵖ) :
    Subsingleton ((diagSing (anSphXG fixedSN J ∅)).obj s) := by
  refine ⟨fun a b => (((anSphXG fixedSN J ∅).obj s).toSSetObjEquiv s).injective ?_⟩
  exact ContinuousMap.ext fun _ => funext fun i => Fin.elim0 i

private def emptyProductVertex : (diagSing (anSphXG fixedSN J ∅)) _⦋0⦌ :=
  (((anSphXG fixedSN J ∅).obj (op ⦋0⦌)).toSSetObjEquiv (op ⦋0⦌)).symm
    (ContinuousMap.const _ (emptyProductTuple J (op ⦋0⦌)))

/-- The vertex selected by the literal identity-label insertion on the empty support. -/
def analyticSphereEmptyVertex : (E0an.obj (rigC PZ CT hRT J ∅)) _⦋0⦌ :=
  (analyticSphereProductInclE0an J ∅).app (op ⦋0⦌) (emptyProductVertex J)

theorem analyticSphereProductInclE0an_retr_const (S : Finset (Fin n)) :
    analyticSphereProductInclE0an J S ≫ E0an.map (retrCT J (Finset.empty_subset S)) =
      SSet.const (analyticSphereEmptyVertex J) := by
  have h : diagSingMap (analyticSphereProductToEmpty J S) =
      SSet.const (emptyProductVertex J) :=
    NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun _ =>
      (emptyProductSimplex_subsingleton J s).elim _ _)
  rw [analyticSphereProductInclE0an_retr, h, SSet.const_comp]
  rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
