module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DiagonalComparison
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.RowEvaluationWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.ConstantDegeneracy
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.IdentityRoof
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.BifibrantReplacement

@[expose] public section

/-!
# Levelwise weak equivalences of simplicial objects in simplicial sets

`weak_of_op_mk`: a map of functors `SimplexCategoryᵒᵖ ⥤ SSet` whose components at the objects
`⦋q⦌`, `q : ℕ`, are weak equivalences has all its components weak equivalences.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.HamDiag

section Model

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd

variable {M : Type u} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]

lemma weak_of_op_mk {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    (h : ∀ q : ℕ, SSetW.IsWeakEquivalence (f.app (op (SimplexCategory.mk q)))) :
    ∀ n, SSetW.IsWeakEquivalence (f.app n) := by
  intro n
  induction n using Opposite.rec with
  | op n => exact h n.len

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (D : SimplicialModelData M)

end Model

end StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan
