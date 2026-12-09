module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.OrderedComplexFaces

@[expose] public section

/-!
# Pointwise transport along equalities of simplicial sets

`eqToHom_app_self`, `eqToHom_app_eq`: the components of `eqToHom` for an equality of simplicial sets
are the identity for an equality `X = X`, and do not depend on the proof of the equality.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates

open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp
 StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord

variable {m : ℕ} {Kc : OrdComplex m}

/-! ### Pointwise transport -/

lemma eqToHom_app_self {X : SSet.{u}} (h : X = X) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (eqToHom h).app U x = x := rfl

lemma eqToHom_app_eq {X Y : SSet.{u}} (h₁ h₂ : X = Y) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (eqToHom h₁).app U x = (eqToHom h₂).app U x := rfl

variable (d : Kc.K.{u + 1} ⟶ SimplicialNerve GammaSpace.{u})

end StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates

end
