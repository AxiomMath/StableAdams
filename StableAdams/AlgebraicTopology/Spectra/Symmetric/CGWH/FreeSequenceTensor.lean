module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSpectrum
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Day products of free symmetric sequences
-/

universe u

open CategoryTheory MonoidalCategory Limits Opposite

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor MonoidalCategory.ExternalProduct

variable (a b : ℕ) (B K : PtCGWH.{u})

/-- The two free sequences. -/
noncomputable abbrev fX : TopSymSeq.{u} := (seqFree a).obj B

/-- The two free sequences. -/
noncomputable abbrev fY : TopSymSeq.{u} := (seqFree b).obj K

/-- The external product of the two free sequences. -/
noncomputable abbrev fXY : FiniteBijection × FiniteBijection ⥤ PtCGWH.{u} :=
  (fX a B).functor ⊠ (fY b K).functor

end StableAdams.SectionedFibrationClassification.TopSp
