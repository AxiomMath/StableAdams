module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.SequenceComparison
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.EventuallyBijective
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.SequentialColimit
import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.LocalizationTelescope
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.SequentialColimit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (q : ℕ)

private abbrev F := mayZeroSectionGammaGradeSeq (singularLocalTwoSphere p) ⋙
  SSet.homologyFunctor liftedIntegerCoefficient q
private abbrev G := originalMayEvenTargetSeq p q
private abbrev Z := strictEvenRankNonnegativeHomology p q 0
private abbrev shiftIso :=
  strictEvenRankTranslationSeq_zeroIso p _ (originalMayStrictEvenRankOne_image_grade p) q

private def targetCocone : Cocone (G p q) :=
  (Cocone.precompose (shiftIso p q).inv).obj (constCocone ℕ (Z p q))

private def targetColimit : IsColimit (targetCocone p q) :=
  (IsColimit.precomposeInvEquiv (shiftIso p q) _).symm (isColimitConstCocone ℕ (Z p q))

/-- The stabilized comparison sends literal grade homology into the target's zero
half-rank by the actual fibre map followed by inverse target translation. -/
def originalMayStabilizedGradeHomology : colimit (F p q) ⟶ Z p q :=
  colimit.desc _ ((Cocone.precompose (originalMayLiteralGradeComparison p q)).obj (targetCocone p q))

private theorem stage (k : ℕ) :
    colimit.ι (F p q) k ≫ originalMayStabilizedGradeHomology p q =
      (originalMayLiteralGradeComparison p q).app k ≫ (targetCocone p q).ι.app k :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency false in
theorem originalMayStabilizedGradeHomology_ι (k : ℕ) :
    colimit.ι (F p q) k ≫ originalMayStabilizedGradeHomology p q =
      (originalMayGradeHomologyIso p k q).inv ≫
        SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q ≫
          (shiftIso p q).inv.app k := by
  simpa only [targetCocone, Cocone.precompose_obj_ι, NatTrans.comp_app, show (constCocone ℕ (Z p q)).ι.app k = 𝟙 _ from rfl,
    Category.comp_id, originalMayLiteralGradeComparison_app, Category.assoc] using stage p q k

/-- A single bijectivity statement in each degree is equivalent to both eventual
conditions for the actual comparison on literal May grades. -/
theorem originalMay_gradeEventual_iff_bijective :
    gradeHomologyEventual (originalMayLiteralGradeComparison p q) ↔
      Function.Bijective (originalMayStabilizedGradeHomology p q) := by
  constructor
  · intro h
    exact ActionBar.bijective_colim_of_loc _ (colimit.isColimit _) (targetColimit p q) _
      (stage p q) h.1 h.2
  · exact loc_of_bijective_colim _ (colimit.isColimit _) (targetColimit p q) _ (stage p q)

end StableAdams.EvenPicardSpectrum.MayRectification
