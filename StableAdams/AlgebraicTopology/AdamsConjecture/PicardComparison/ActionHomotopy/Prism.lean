module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.Quasicategory.Core.PrismVerticalEdge
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.RelativeLift
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.ComparisonHomotopy
import StableAdams.AlgebraicTopology.Quasicategory.Core.JHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyInvariance
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.PrismLift
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FibrantLocalizationCore
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.CoreHomotopyTests
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.SquareLiftRange
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.WeakZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev rank (m : ℕ) := (selfEqRankMonoidAction (X p) (m + 1)).actionCat.singNerve
private abbrev K (m : ℕ) := selfEqRankBarSubdivision p (m + 1)
private abbrev L := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)
private abbrev post := DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p
private abbrev ordinary (m : ℕ) := nativeMayRawRankOrdinary (X p) (originalMayStrictLaws p) (m + 1)
private abbrev action (m : ℕ) :=
  firstVertexMap (rank p m) ≫ nativeMayRawRankAction m (nativeMayRawRankAction_laws (X p) m)

local instance markedMixedPrismQuasicategory : (L p).Quasicategory :=
  LocalizationSourceMap.llQuasicategory (WJp p)

/-- The raw mixed prism compares the literal ordinary and pure action endpoints.
Its vertical edge at the subdivision mark must have a square lift that
localizes to an equivalence under the original comparison. -/
def OriginalMayMarkedRawMixedPrism (m : ℕ) : Prop :=
  ∃ (P : K p m ⊗ Δ[1] ⟶ hcNerve.{0, 1} NativeCofSpectrum)
    (e : (hcNerve.{0, 1} (NativeCentralUnitSquares p)) _⦋1⦌),
    ι₀ ≫ P = ordinary p m ≫ MappingComplexComponents.nerveToCoherent NativeCofSpectrum ∧
    ι₁ ≫ P = action p m ∧
    (nativeCentralRawNerve p).app (op ⦋1⦌) e =
      prismVerticalEdge P (selfEqRankBarSubdivisionVertex p (m + 1)) ∧
    IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) e))

set_option maxHeartbeats 1600000 in
/-- The marked raw mixed prism transports the pure action's finite range
to the original positive May stage. -/
theorem originalMayCoreRange_of_markedRawMixedPrism (m : ℕ)
    (mixed : OriginalMayMarkedRawMixedPrism p m) :
    ∃ c : K p m ⟶ (core (L p) : SSet.{1}),
      StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic
        (selfEqRankBarSubdivisionCoreStage p (m + 1) ≫
          degreeFiberToLocalizationCore p (2 * ((m + 1 : ℕ) : ℤ))) c ∧
      ∀ j, j + 3 ≤ 2 * (m + 1) → Function.Bijective
        (realVertexMapPi c (selfEqRankBarSubdivisionVertex p (m + 1)) (j + 2)) := by
  obtain ⟨P, e, h₀, h₁, he, hequiv⟩ := mixed
  let a := ordinary p m ≫ nativeCentralOrdinarySquareNerve p
  have ha : ι₀ ≫ P = a ≫ nativeCentralRawNerve p := by
    exact h₀.trans ((Category.assoc _ _ _).trans
      (congrArg (ordinary p m ≫ ·) (nativeCentralOrdinarySquareNerve_raw p))).symm
  obtain ⟨b, -, hraw⟩ := nativeCentralAction_relative_lift p
    (⊥ : (K p m).Subcomplex) (action p m)
    (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨c, hc, finite⟩ := nativeMayPureReflectedSubdivision_finiteRange_of_squareLift p m b hraw
  obtain ⟨H, hH₀, hH₁, ht⟩ := nativeCentralLocalizedPrism_of_markedRawEdge
    p a b P ha (h₁.trans hraw.symm) (selfEqRankBarSubdivisionVertex p (m + 1)) e he hequiv
  let ordinaryCore := nativeMayReflectedOrdinaryCore (X p) (originalMayStrictLaws p) p m
  obtain ⟨U⟩ := nativeCentralOrdinarySquareNerve_jHomotopy p
  have hU := CTest.JHomotopy.pre U (ordinary p m)
  have hf : ordinaryCore ≫ (core (L p)).ι =
      ordinary p m ≫ nativeCentralOrdinaryLocalization p :=
    nativeMayReflectedOrdinaryCore_ι (X p) (originalMayStrictLaws p) p m
  have hSquare : JHomotopy (a ≫ post p) (ordinaryCore ≫ (core (L p)).ι) := by
    rw [hf]
    simpa only [a, post, Category.assoc] using hU
  obtain ⟨rev⟩ := StableAdams.SectionedFibrationClassification.WeakZigzagEquivalence.jRel_reverse ⟨hSquare⟩
  obtain ⟨aCore, haCore, pad⟩ := exists_core_simpHomotopic_of_ambientJHomotopy
    ordinaryCore (a ≫ post p) rev
  let : Subsingleton (K p m).π₀ := selfEqRankBarSubdivision_components_subsingleton p (m + 1)
  have prismCore : StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic aCore c :=
    simpHomotopic_of_connected_corePrism H (hH₀.trans haCore.symm) (hH₁.trans hc.symm)
      (selfEqRankBarSubdivisionVertex p (m + 1)) ht
  exact ⟨c, Relation.EqvGen.trans _ _ _
    (selfEqRankBarSubdivisionCoreStage_simpHomotopic_reflected p m)
    (Relation.EqvGen.trans _ _ _ pad prismCore), finite⟩

/-- The original May right leg is a stable weak equivalence given the
actual marked mixed prism at each of the finite-range testing ranks. -/
theorem rectifiedMayToEvenPicard_weak_of_markedRawMixedPrisms
    (mixed : ∀ q : ℕ, OriginalMayMarkedRawMixedPrism p ((q + 3) / 2)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) := by
  choose c h range using fun q => originalMayCoreRange_of_markedRawMixedPrism p ((q + 3) / 2) (mixed q)
  refine rectifiedMayToEvenPicard_weak_of_finiteCoreHomotopyTests p c h (fun q j hj => range q j ?_)
  omega

end StableAdams.EvenPicardSpectrum.MayRectification
