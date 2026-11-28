module

public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanEquivalence
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullMappingSpaceKanInstance
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.ReplacementWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.PiZeroMapVertex
public import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift

@[expose] public section

/-!
# The component functor of a simplicial functor on vertices

`pi0Map_mk0`: for a simplicial functor `F`, the functor `pi0Map F` of component categories sends
the class `mk0 v` of a vertex `v` of a mapping complex to the class of the vertex `F v`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory
  HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
 StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace
 StableAdams.GammaSpaceHomotopyTheory.SingularRealizationWeakEquivalence StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK
  StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

attribute [local instance] KanQuillen.modelCategory

lemma pi0Map_mk0 {O P : Type (u + 1)} [EnrichedCategory SSet.{u + 1} O] [EnrichedCategory SSet.{u + 1} P]
    (F : EnrichedFunctor SSet.{u + 1} O P) {a b : O} (v : (EnrichedCategory.Hom a b : SSet.{u + 1}) _⦋0⦌) :
    (pi0Map F).map (mk0 v) = mk0 ((F.map a b).app _ v) := rfl

end StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality
