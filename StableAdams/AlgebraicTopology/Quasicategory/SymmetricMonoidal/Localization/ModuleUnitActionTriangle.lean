module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of equivalence edges along equalities of endpoints

`isEquivEdge_ofEq`: in a quasicategory, an equivalence edge `e` remains an equivalence edge after
its endpoints are replaced by equal vertices (`e.ofEq h₀ h₁`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

noncomputable section

universe u

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
  StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (p : ℕ)

attribute [local instance] StableAdams.SmashingLocalization.symSimplicial stableModelStructure

lemma isEquivEdge_ofEq {X : SSet.{u}} [X.Quasicategory] {x₀ x₁ y₀ y₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) (h₀ : x₀ = y₀)
    (h₁ : x₁ = y₁) (he : IsEquivEdge e) : IsEquivEdge (e.ofEq h₀ h₁) := by
  subst h₀ h₁
  exact he

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
