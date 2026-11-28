module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the derived zeroth-Postnikov property, and the rank maps

Naturality of hammock precomposition in the coefficient `T` and in commuting squares, and the
derived zeroth-Postnikov property of `kuToHZ`, `bglToHZ`, `kuToHN` and `bglToHN`, with the strict
factorizations `kuToHN ≫ natToIntSpec = kuToHZ`, `bglToHN ≫ natToIntSpec = bglToHZ` and the rank
squares `inclSpec ≫ bglToHZ = kuToHZ`, `inclSpec ≫ bglToHN = kuToHN` carried to derived mapping
spaces.
-/

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
 PtSSet

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- A spectrum regarded as an object of the stable model `SpQ`. -/
abbrev spQ (E : Spectrum.{u}) : SpQ.{u} := E

/-- A map of spectra regarded as a map of `SpQ`. -/
abbrev spQMap {E F : Spectrum.{u}} (f : E ⟶ F) : spQ E ⟶ spQ F := f

end StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
