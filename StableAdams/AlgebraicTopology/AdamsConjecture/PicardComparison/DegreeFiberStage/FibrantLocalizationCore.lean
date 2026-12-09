module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.LocalizationCore
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
import StableAdams.AlgebraicTopology.Quasicategory.Core.JHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.ToLocalizationCore
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (laws : MayOperatorBarGrothLaws X)

private abbrev K (m : ℕ) := nerve (simplexCategoryOf (selfEqRankSing X (m + 1)))
private abbrev L (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

local instance reflectedOrdinaryLLQuasicategory (p : ℕ) : (L p).Quasicategory :=
  LocalizationSourceMap.llQuasicategory (WJp p)

private theorem reflected_core_exists (p m : ℕ) :
    ∃ f : K X m ⟶ (core (L p) : SSet.{1}),
      f ≫ (core (L p)).ι =
        nativeMayRawRankOrdinary X laws (m + 1) ≫ nativeCentralOrdinaryLocalization p ∧
      StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic (nativeMayRawRankOrdinaryCore X laws p m) f := by
  obtain ⟨H⟩ := nativeCentralOrdinaryLocalization_jHomotopy p
  apply exists_core_simpHomotopic_of_ambientJHomotopy
  rw [nativeMayRawRankOrdinaryCore_ι]
  exact StableAdams.SectionedFibrationClassification.CTest.JHomotopy.pre H (nativeMayRawRankOrdinary X laws (m + 1))

/-- The exact reflected ordinary rank diagram lands in the localization core. -/
def nativeMayReflectedOrdinaryCore (p m : ℕ) : K X m ⟶ (core (L p) : SSet.{1}) :=
  (reflected_core_exists X laws p m).choose

@[reassoc]
theorem nativeMayReflectedOrdinaryCore_ι (p m : ℕ) :
    nativeMayReflectedOrdinaryCore X laws p m ≫ (core (L p)).ι =
      nativeMayRawRankOrdinary X laws (m + 1) ≫ nativeCentralOrdinaryLocalization p :=
  (reflected_core_exists X laws p m).choose_spec.1

/-- The two actual ordinary endpoints are homotopic inside the same core. -/
theorem nativeMayRawRankOrdinaryCore_simpHomotopic_reflected (p m : ℕ) :
    StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic (nativeMayRawRankOrdinaryCore X laws p m)
      (nativeMayReflectedOrdinaryCore X laws p m) :=
  (reflected_core_exists X laws p m).choose_spec.2

/-- The actual degree-fibre map becomes the reflected ordinary endpoint
up to a simplicial homotopy in the localization core. -/
theorem selfEqRankBarSubdivisionCoreStage_simpHomotopic_reflected (p : ℕ) [Fact p.Prime]
    (m : ℕ) :
    StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic
      (selfEqRankBarSubdivisionCoreStage p (m + 1) ≫
        degreeFiberToLocalizationCore p (2 * ((m + 1 : ℕ) : ℤ)))
      (nativeMayReflectedOrdinaryCore (singularLocalTwoSphere p) (originalMayStrictLaws p) p m) := by
  rw [selfEqRankBarSubdivisionCoreStage_core]
  exact nativeMayRawRankOrdinaryCore_simpHomotopic_reflected _ _ p m

end StableAdams.EvenPicardSpectrum.MayRectification
