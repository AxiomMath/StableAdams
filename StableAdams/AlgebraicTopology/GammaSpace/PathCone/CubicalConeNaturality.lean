module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.SimplicialEnrichment
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.TruncatedCone

@[expose] public section

/-!
# Enriched composition of families, simplexwise

For families `x : L ⟶ mapC A B` and `y : L ⟶ mapC B X` of maps of reduced Γ-diagrams parametrized by
a simplicial set `L`, `lift_app_eComp` computes the enriched composite `lift x y ≫ eComp` on each
simplex of `L` as `diagComp`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CubicalConeNaturality.OrdN

open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp
  StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone.OrdT

variable {m : ℕ} {Kc : OrdComplex m} {d : Kc.K.{u + 1} ⟶ SimplicialNerve GammaSpace.{u}}

/-! ### Enriched composition of families -/

section Source

variable {T T' T'' : GammaSpace.{u}} {P : SSet.{u}}

lemma lift_app_eComp {A B X : GammaSpace.{u}} {L : SSet.{u}} (x : L ⟶ mapC A B)
    (y : L ⟶ mapC B X) (U : SimplexCategoryᵒᵖ) (l : L.obj U) :
    (lift x y ≫ eComp SSet.{u} A B X).app U l = diagComp (x.app U l) (y.app U l) := rfl

end Source

end StableAdams.GammaSpaceHomotopyTheory.CubicalConeNaturality.OrdN

end
