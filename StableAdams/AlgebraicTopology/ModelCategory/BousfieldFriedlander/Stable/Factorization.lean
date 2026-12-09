module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential stable model category and its factorizations

The Bousfield–Friedlander stable model of sequential spectra is
`SequentialStableModelStructure.stableModelCategory` on `SpQ = QLoc stableData`, with simplicial
structure `SequentialStableModelStructure.stableSimplicialCategory` (`sHom = Spectrum.mapSSet`) and
simplicial model data `SequentialStableModelStructure.stableSimplicialModelData`, whose functorial
factorizations are `sF₁` and `sF₂`. Cofibrant objects are the strictly cofibrant spectra; stable
fibrant objects are exactly the levelwise Kan `Ω`-spectra
(`SequentialStableModelStructure.isFibrant_stable_iff`); weak equivalences are the stable weak
equivalences (`stable_weak_iff`, from `StablePushoutMayerVietoris.wQ_iff`).
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SimplicialCategory MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
 Spectrum

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel stableModelCategory
  stableSimplicialCategory

/-- The sequential stable model category (type synonym of `Spectrum`). -/
abbrev SpQ : Type (u + 1) := TwoSidedNerveBarComparison.QLocalModel.QLoc StablePushoutMayerVietoris.stableData.{u}

/-- The stable factorization data. -/
abbrev sF₁ := stableSimplicialModelData.{u}.factCof
/-- The stable factorization data. -/
abbrev sF₂ := stableSimplicialModelData.{u}.factTrivCof

lemma stable_weak_iff {E F : SpQ.{u}} (f : E ⟶ F) :
    weakEquivalences SpQ.{u} f ↔ IsStableWeakEquivalence (f : (E : Spectrum.{u}) ⟶ (F : Spectrum.{u})) :=
  StablePushoutMayerVietoris.wQ_iff f

variable {J : Type} [Finite J]

end StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
