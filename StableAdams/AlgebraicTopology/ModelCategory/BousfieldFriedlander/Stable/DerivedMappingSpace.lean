module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.LocalizationAxioms
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full derived mapping spaces of the sequential stable model on bifibrant objects

Ingredient of `sequential-cofibrant-fibrant-full-mapping-comparison`: the separate-universe record
`simplicial-model-hammock-enrichment-weak-comparison` (`UniverseGeneralHammockComparison.HamEnrU`) instantiated at the actual
Bousfield–Friedlander stable model of sequential spectra (`SequentialStableModelStructure.stableModelCategory` on
`QLoc stableData`, simplicial structure `SequentialStableModelStructure.stableSimplicialCategory` = `mapSSet`, simplicial
model data `SequentialStableModelStructure.stableSimplicialModelData` with its functorial factorizations).

For bifibrant `A, Z` (cofibrant and stable fibrant, i.e. Kan `Ω`-spectra) the specified function
complex `map_seq(A, Z)` is identified with the Dwyer–Kan hammock mapping space of the full stable
model category through the exact retained maps `e`, `a` and the bifibrant inclusion/replacement:
`e`, `a` are Dwyer–Kan equivalences, every `eHom A Z` is weak, the inclusion `𝓜_cf ⥤ 𝓜` is weak on
hammock mapping spaces and the prescribed bifibrant replacement `R Q` is the inverse comparison.

Scope: the endpoints are bifibrant; the extension to arbitrary cofibrant `A` and stable fibrant
`Z` through ordinary replacement zigzags is not proved here.
-/

open CategoryTheory Limits HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

open StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure Spectrum PtSSet StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel stableModelCategory stableSimplicialCategory

instance stableHasColimitsOfSize00 :
    HasColimitsOfSize.{0, 0} (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
  hasColimitsOfSizeShrink.{0, 0, u, u} Spectrum.{u}

instance stableHasLimitsOfSize00 :
    HasLimitsOfSize.{0, 0} (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
  hasLimitsOfSizeShrink.{0, 0, u, u} Spectrum.{u}

end StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts
