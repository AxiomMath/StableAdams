module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.LocalizationCore
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FamilyEdgeClass
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.ToLocalization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive Picard core stage is the localized ordinary rank endpoint in the core

Kitchloo, proof of Theorem 5.12.

At positive rank the stage map into the actual Picard degree fibre, followed by the comparison
to the core of `LL (WJp p)`, is literally the core factor of the ordinary rank chain.  This
cancels the monomorphic core inclusion in `selfEqRankBarSubdivisionCoreStage_toLL`.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

theorem degreeFiberToLocalizationCore_ι (d : ℤ) :
    degreeFiberToLocalizationCore p d ≫ (Core.core (LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p))).ι =
      originalPicardDegreeToFibre p d ≫ StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp p :=
  rfl

/-- **Row 113 positive stage endpoint in the core.** -/
theorem selfEqRankBarSubdivisionCoreStage_core :
    selfEqRankBarSubdivisionCoreStage p (m + 1) ≫
        degreeFiberToLocalizationCore p (2 * ((m + 1 : ℕ) : ℤ)) =
      nativeMayRawRankOrdinaryCore (singularLocalTwoSphere p) (originalMayStrictLaws p) p m := by
  refine (cancel_mono (Core.core (LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p))).ι).1 ?_
  refine ((Category.assoc _ _ _).trans (selfEqRankBarSubdivisionCoreStage_toLL p (m + 1))).trans ?_
  exact (nativeMayRawRankOrdinaryCore_ι (singularLocalTwoSphere p) (originalMayStrictLaws p) p m).symm

end StableAdams.EvenPicardSpectrum.MayRectification
