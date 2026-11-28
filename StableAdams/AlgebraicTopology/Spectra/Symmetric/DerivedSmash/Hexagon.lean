module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.PermuteVariables
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection

@[expose] public section

/-!
# Functor quasicategories of curried three-variable functors

For every `CofW` class `W` (`W_Ω`, `W_{J_p}`), `V3 W = Fun(L, Fun(L, Fun(L, L)))` is the functor
quasicategory of curried three-variable functors on the localization `L = LL W`, and `N3 W` is
its restriction target, with the three variables on the nerve of `SymmetricSpectrum`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

/-- The functor quasicategory of curried three-variable functors on `L`. -/
abbrev V3 := Fun (LL W) (Fun (LL W) (Fun (LL W) (LL W)))

/-- Its restriction target. -/
abbrev N3 := Fun (nerve SymmetricSpectrum) (Fun (nerve SymmetricSpectrum)
  (Fun (nerve SymmetricSpectrum) (LL W)))

variable {W}

variable (W)

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
