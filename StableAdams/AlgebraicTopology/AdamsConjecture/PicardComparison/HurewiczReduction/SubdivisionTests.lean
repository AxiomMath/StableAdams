module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.HigherHomotopyTests

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open private firstGroups coreReal from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap

/-- The first-vertex and rank-subdivision charts compare the same marked
higher group of the actual May stage and its label coordinate. -/
theorem originalMayCoreHomotopyOfLabel_bijective_iff_subdivision (k j : ℕ) :
    Function.Bijective (originalMayCoreHomotopyOfLabel p k j) ↔
      Function.Bijective (realVertexMapPi (selfEqRankBarSubdivisionCoreStage p k)
        (selfEqRankBarSubdivisionVertex p k) (j + 2)) := by
  rw [originalMayCoreHomotopyOfLabel_bijective_iff,
    selfEqRankBarCoreHomotopyMap_bijective_iff]
  let x := selfEqRankBarSubdivisionVertex p k
  let f := selfEqRankBarSubdivisionInclude p k
  let g := originalMaySubdivisionCoreStage p k
  change Function.Bijective (homotopyGroupMap (Fin (j + 2))
    (SSet.toTop.map g).hom (SSet.toTop.map f (vertex x))) ↔
    Function.Bijective (realVertexMapPi (f ≫ g) x (j + 2))
  rw [realVertexMapPi, bijective_hgMap_iff,
    StableAdams.SectionedFibrationClassification.SimpWeak.toTop_comp_hom, homotopyGroupMap_comp]
  exact (Function.Bijective.of_comp_iff _
    ((selfEqRankBarSubdivisionInclude_weak p k).2 (j + 1) (vertex x))).symm

/-- The May right leg is a stable weak equivalence if the actual marked
subdivision maps are bijective on the finite higher ranges. -/
theorem rectifiedMayToEvenPicard_weak_of_finiteSubdivisionStageTests
    (higher : ∀ q : ℕ, ∀ j ≤ q + 1,
      Function.Bijective (realVertexMapPi (selfEqRankBarSubdivisionCoreStage p ((q + 3) / 2 + 1))
        (selfEqRankBarSubdivisionVertex p ((q + 3) / 2 + 1)) (j + 2))) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_finiteHigherLabelTests p fun q j hj =>
    (originalMayCoreHomotopyOfLabel_bijective_iff_subdivision p _ j).mpr (higher q j hj)

end StableAdams.EvenPicardSpectrum.MayRectification
