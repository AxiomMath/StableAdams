module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.FiniteRange
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.FiniteRange
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LiftHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SimplicialHomotopy

@[expose] public section

open CategoryTheory Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SmashingLocalization StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure WJp)

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X Rank from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.FiniteRange
open private qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
attribute [local instance] symSimplicial

/-- Every square lift over the prescribed raw action on the actual subdivision gives a
reflected core endpoint with the finite range, including lifts chosen by a mixed prism. -/
theorem nativeMayPureReflectedSubdivision_finiteRange_of_squareLift (p : ℕ) [Fact p.Prime] (m : ℕ)
    (b : selfEqRankBarSubdivision p (m+1) ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p))
    (hb : b ≫ nativeCentralRawNerve p =
      firstVertexMap (Rank p m) ≫ nativeMayRawRankAction m (nativeMayRawRankAction_laws (X p) m)) :
    letI := centralModelStructure p
    letI := qcat p
    ∃ c : selfEqRankBarSubdivision p (m+1) ⟶ (core (LocalizedFunctorJHomotopy.LL.{0,1} (WJp p)) : SSet.{1}),
      c ≫ (core (LocalizedFunctorJHomotopy.LL.{0,1} (WJp p))).ι =
        b ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p ∧
      ∀ j, j+3 ≤ 2*(m+1) → Function.Bijective
        (realVertexMapPi c (selfEqRankBarSubdivisionVertex p (m+1)) (j+2)) := by
  let := centralModelStructure p
  let := qcat p
  obtain ⟨a,c,ha,hc,hr⟩ := originalMayPureReflectedSubdivision_with_finiteRange p m
    (nativeMayRawRankAction_laws (X p) m)
  let f := firstVertexMap (Rank p m)
  obtain ⟨d,hd,hom⟩ := nativeCentralAction_lifts_coreHomotopy p (f ≫ a) b
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ha).trans hb.symm)) c
    (hc.trans (Category.assoc _ _ _).symm)
  refine ⟨d,hd,fun j hj => ?_⟩
  have eq := simpHomotopic_realizedPi_bijective_iff hom
    (vertex (selfEqRankBarSubdivisionVertex p (m+1))) (j+2)
  simp only [realVertexMapPi, bijective_hgMap_iff] at *
  exact eq.mp (hr j hj)

end StableAdams.EvenPicardSpectrum.MayRectification
