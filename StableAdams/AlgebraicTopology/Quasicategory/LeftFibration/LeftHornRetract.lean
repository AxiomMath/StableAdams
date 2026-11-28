module

public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftAnodyne
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Left horns are retracts of initial cylinders; pushout-products of left anodyne maps

Every left horn `H = Λ_k[n] ↪ Δ[n]` (`n ≥ 1`, `k < n`) is an arrow retract of
`({0} × Δ[n]) ∪ (Δ[1] × H) ↪ Δ[1] × Δ[n]`, via `s(i) = (0, i)` for `i ≤ k`, `s(i) = (1, i)` for `i > k`,
and `r(0, i) = min(i, k)`, `r(1, i) = max(i, k)`. Consequently the pushout-product of a left anodyne
map with a monomorphism (in either order) is left anodyne.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

/-! ### Pushout-products with left anodyne maps -/

section PushoutProducts

universe u

open SSet

/-- **The reversal of a left anodyne map is right anodyne.** -/
lemma rightAnodyne_op_of_leftAnodyne {A B : SSet.{u}} {j : A ⟶ B} (hj : leftAnodyne j) :
    rightAnodyne (opFunctor.map j) := by
  intro X Y p hp
  have h1 := hj _ ((leftFibrations_op_iff p).2 hp)
  have h2 := (hasLiftingProperty_op_iff j (opFunctor.map p)).2 h1
  exact (HasLiftingProperty.iff_of_arrow_iso_right (opFunctor.map j)
    (Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm)).1 h2

variable {X₁ Y₁ X₂ Y₂ : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂}

/-- **The pushout-product of a monomorphism with a left anodyne map is left anodyne.** -/
lemma leftAnodyne_pushoutObjObjι (sq : (curriedTensor SSet.{u}).PushoutObjObj i j) [Mono i]
    (hj : leftAnodyne j) : leftAnodyne sq.ι := by
  apply leftAnodyne_of_rightAnodyne_op
  have : Mono (opFunctor.map i) := (opEquivalence.functor).map_mono i
  refine (rightAnodyne.{u}.arrow_mk_iso_iff (pushoutObjObjOpArrowIso sq)).2 ?_
  exact rightAnodyne_pushoutObjObjι (pushoutObjObjOp sq) (rightAnodyne_op_of_leftAnodyne hj)

/-- **The pushout-product of a left anodyne map with a monomorphism is left anodyne.** -/
lemma leftAnodyne_pushoutObjObjι' (sq : (curriedTensor SSet.{u}).PushoutObjObj i j) [Mono j]
    (hi : leftAnodyne i) : leftAnodyne sq.ι := by
  apply leftAnodyne_of_rightAnodyne_op
  have : Mono (opFunctor.map j) := (opEquivalence.functor).map_mono j
  refine (rightAnodyne.{u}.arrow_mk_iso_iff (pushoutObjObjOpArrowIso sq)).2 ?_
  exact rightAnodyne_pushoutObjObjι' (pushoutObjObjOp sq) (rightAnodyne_op_of_leftAnodyne hi)

end PushoutProducts

universe u

end StableAdams.SectionedFibrationClassification
