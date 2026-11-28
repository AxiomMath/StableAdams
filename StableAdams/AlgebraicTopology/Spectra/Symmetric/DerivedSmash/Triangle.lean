module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.NatTransDescent
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Hexagon

@[expose] public section

/-!
# Functor quasicategories of curried two-variable functors

For every `CofW` class `W` (`W_Ω`, `W_{J_p}`), `V2 W = Fun(L, Fun(L, L))` is the functor
quasicategory of curried two-variable functors on the localization `L = LL W`, `N2 W` is its
restriction target, with both variables on the nerve of `SymmetricSpectrum`, and `RA2 W` is the
class of relative bifunctors.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

/-! ### Two-variable curried vertices -/

/-- The functor quasicategory of curried two-variable functors on `L`. -/
abbrev V2 := Fun (LL W) (Fun (LL W) (LL W))

/-- Its restriction target. -/
abbrev N2 := Fun (nerve SymmetricSpectrum) (Fun (nerve SymmetricSpectrum) (LL W))

/-- Relative bifunctors. -/
abbrev RA2 := RelAll (W.prod W) W

variable {W}

variable (W)

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
