module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.UniverseLiftComponents
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.HammockComponents
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.HomotopyCategory.EnrichedFunctorComponents
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hammock components and the components of the simplicial category of `L(C, W)`

For a relative category `(C, W)`, the functor
**`chi`** `= lam ⋙ π₀(unit) ⋙ ulPi0 : π₀H(C, W) ⥤ π₀(ULiftEnr Q H(C, W))` compares the hammock
components with the components of the simplicial category of `L(C, W)`. It is fully faithful
(`chi_faithful`, `chi_full`).
-/

open CategoryTheory Simplicial Opposite

noncomputable section

universe v w

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.SimpComp StableAdams.GammaSpaceHomotopyTheory
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- **The comparison of hammock components with the components of `L(C, W)`'s simplicial category.** -/
def chi : Pi0 W ⥤ Pi0Cat (StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))) :=
  lam W ⋙ pi0Map (SimplicialIndexBarEvaluation.SCatQ.unit (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W)) ⋙
    ulPi0 (SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))

lemma chi_faithful : (chi W).Faithful := by
  have := lam_faithful W
  have := pi0Map_faithful (unitPi0_bij (C := StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))
  have := ulPi0_faithful (C := SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))
  unfold chi
  infer_instance

lemma chi_full : (chi W).Full := by
  have := lam_full W
  have := pi0Map_full (unitPi0_bij (C := StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))
  have := ulPi0_full (C := SimplicialIndexBarEvaluation.SCatQ.QCat (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.HCat W))
  unfold chi
  infer_instance

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
