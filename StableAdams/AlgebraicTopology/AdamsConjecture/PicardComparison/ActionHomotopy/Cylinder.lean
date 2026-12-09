module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.Cylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSourceEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingChartedComposition
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification.Binerve StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

private abbrev RawRankBar (X : PtSSet.{1}) (m : ℕ) :=
  nerve (simplexCategoryOf (selfEqRankSing X (m + 1)))

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X) (m : ℕ)

private abbrev actualSource : RawRankBar X m ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  nativeMayRawRankCoherent X h (m + 1)

private abbrev actualTarget : RawRankBar X m ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  firstVertexMap (selfEqRankSing X (m + 1)) ≫
    nativeMayRawRankAction m (nativeMayRawRankAction_laws X m)

set_option maxHeartbeats 1200000 in
private def mixedSimplex {U : SimplexCategoryᵒᵖ}
    (s : (RawRankBar X m).obj U) (t : (Δ[1] : SSet.{1}).obj U) :
    MayMixedPrismMaps (mayPrismColour t) ((actualSource X h m).app U s) ((actualTarget X m).app U s) where
  crossing a b _ _ :=
    nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s (stdSimplex.asOrderHom t) ⟨a⟩ ⟨b⟩
  comp_source a c b hac _ _ hc hb :=
    nativeMayMixedRankGapHom_comp_source_of_evaluation X h m s (stdSimplex.asOrderHom t)
      ⟨a⟩ ⟨c⟩ ⟨b⟩ hac hc (nativeMayMixedGapSourceEvaluation_of_colours X m (nativeMayRawRankAction_laws X m)
        s (stdSimplex.asOrderHom t) ⟨a⟩ ⟨c⟩ ⟨b⟩ hac hc hb)
  comp_target a c b _ hcb ha hc _ :=
    nativeMayMixedRankGapHom_comp_target X h m s (stdSimplex.asOrderHom t) ⟨a⟩ ⟨c⟩ ⟨b⟩ ha hc hcb

set_option maxHeartbeats 1200000 in
/-- The mixed cylinder from the literal ordinary positive-rank
subdivision to its first-vertex coherent action. -/
def nativeMayRawRankMixedCylinder :
    MayMixedCylinderMaps (actualSource X h m) (actualTarget X m) where
  simplex _ s t := mixedSimplex X h m s t
  crossing_restriction θ s t a b ha hb :=
    nativeMayMixedRankGapHom_restrict X m h (nativeMayRawRankAction_laws X m)
      s θ.unop (stdSimplex.asOrderHom t) ⟨a⟩ ⟨b⟩ ha hb

theorem nativeMayRawRankMixedCylinder_crossing {U : SimplexCategoryᵒᵖ}
    (s : (RawRankBar X m).obj U) (t : (Δ[1] : SSet.{1}).obj U)
    (a b : ULift.{0} (Fin (U.unop.len + 1)))
    (ha : mayPrismColour t a = 0) (hb : mayPrismColour t b ≠ 0) :
    ((nativeMayRawRankMixedCylinder X h m).simplex U s t).crossing a b ha hb =
      nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s
        (stdSimplex.asOrderHom t) ⟨a⟩ ⟨b⟩ := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
