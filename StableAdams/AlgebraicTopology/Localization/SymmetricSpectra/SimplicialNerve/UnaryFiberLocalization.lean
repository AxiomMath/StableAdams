module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LocalizationComparison
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LaxConeAlgebra
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- The actual unary fibre tensor followed by inclusion in the central
localization of all symmetric spectra. -/
abbrev nativeMayUnaryCentralLocalization (p : ℕ) :
    (specY (WJp p)).obj (CoCart.pt 1) ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  LocalizedFunctorJHomotopy.LMap (fib1 (C := CofSp)) (fib1_rel (WCW (WJp p))) ≫ nativeCentralCofLocIncl p

/-- On native ordinary chains in the unary fibre, applying the fibre tensor
after localization gives the same map as applying it to the chain first. -/
theorem nativeMayUnaryCentralLocalization_source (p : ℕ) :
    (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1) ≫
      nativeMayUnaryCentralLocalization p =
    LocalizedFunctorJHomotopy.nerveF (fib1 (C := CofSp)) ≫ nativeCentralUnreflectedLocalization p := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nativeCentralCofLocIncl p)
      (LocalizedFunctorJHomotopy.ell_natural (fib1 (C := CofSp)) (fib1_rel (WCW (WJp p)))).symm).trans
      (Category.assoc _ _ _))

end StableAdams.EvenPicardSpectrum.MayRectification
