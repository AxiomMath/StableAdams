module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SymmetricSequence
public import StableAdams.CategoryTheory.Monoidal.Mod.Limits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSpectrum
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

@[expose] public section

/-!
# Limits and colimits of symmetric spectra are computed levelwise
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor

instance : HasLimitsOfSize.{0, 0} PtCGWH.{u} := inferInstance

end StableAdams.SectionedFibrationClassification.TopSp
