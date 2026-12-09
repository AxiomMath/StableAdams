module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.TwoSidedBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The regular monoid bar `B(X, G, G)` and its augmentation

For a continuous right action `α` of a monoid `G` on `X`, `leftReg α` is `G` acting on itself by left
multiplication and `regBar α = B(X, G, G)` the two-sided bar category. `regAug α` is the
augmentation `B(X, G, G) → X`, `(x, g₁, …, g_q, h) ↦ x g₁ ⋯ g_q h`, given on objects by
`(x, h) ↦ x h` (`regOb`).
-/

open CategoryTheory Opposite Topology Simplicial StableAdams.SimplicialSpaceRealization StableAdams.SectionedFibrationClassification

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]

/-! ### The regular bar -/

variable (α : ContRightAction X G)

/-- `G` acting on itself by left multiplication. -/
def leftReg : ContLeftAction G G where
  act g h := g * h
  one_act := one_mul
  mul_act := mul_assoc
  cgY := α.cgG
  whY := α.whG
  continuous_act := α.continuous_mul

/-- **The regular bar `B(X, G, G)`.** -/
abbrev regBar : ContArrowCat.{u} := α.twoSidedCat (leftReg α)

/-- The objects map `(x, h) ↦ x h`. -/
def regOb : C(KSpace (X × G), X) := ⟨fun o => α.act (show X × G from o).1 (show X × G from o).2, α.continuous_act⟩

/-- **The augmentation** `B(X, G, G) → X`, `(x, g₁, …, g_q, h) ↦ x g₁ ⋯ g_q h`. -/
def regAug : (regBar α).internalNerve ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of X) :=
  Principalization.invAug (regBar α) (Z := TopCat.of X) (regOb α) fun m => by
    change α.act _ (_ * _) = α.act (α.act _ _) _
    rw [α.act_mul]
    rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
