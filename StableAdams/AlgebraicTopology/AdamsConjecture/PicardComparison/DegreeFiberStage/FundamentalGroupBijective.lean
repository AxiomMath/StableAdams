module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FirstVertexReplacement
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnitScalar

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem originalMayDegreeFiberStage_piOne (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Function.Bijective (realVertexMapPi (selfEqRankBarSubdivisionCoreStage p (m+1))
      (selfEqRankBarSubdivisionVertex p (m+1)) 1) := by
  have h := (selfEqRankBarCoreHomotopyMap_bijective_iff p (m+1) 0).mp
    ((originalMayCoreLoopOfUnit_bijective_iff p m).mp (originalMayCoreLoopOfUnit_bijective p m))
  let v := selfEqRankBarSubdivisionVertex p (m+1)
  let f := selfEqRankBarSubdivisionInclude p (m+1)
  let g := originalMaySubdivisionCoreStage p (m+1)
  change Function.Bijective (realVertexMapPi (f ≫ g) v 1)
  rw [realVertexMapPi, bijective_hgMap_iff, SimpWeak.toTop_comp_hom, homotopyGroupMap_comp]
  exact h.comp ((selfEqRankBarSubdivisionInclude_weak p (m+1)).2 0 (vertex v))

open private K comparison from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FirstVertexReplacement
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

end StableAdams.EvenPicardSpectrum.MayRectification
