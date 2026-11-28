module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.EvaluationZeroLaxMonoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSpectrum
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The free symmetric spectrum `F₀` as a free module

Model: `TopSymSpectrum.{u} = Mod TopSymSeq.{u} sphere` (universe zero).

`freeZero_eq_freeModule`: `F₀A` is, by definition, the free module `sphereT.{u} ⊙ A[0]` on the
symmetric sequence `A[0] = seqFree.{u} 0 A` concentrated in degree zero.
-/

universe u

open CategoryTheory MonoidalCategory Limits BraidedCategory MonoidalClosed Simplicial

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp.RelSmash StableAdams.SectionedFibrationClassification.SymSp.ModLim
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

/-! ### `F₀A = sphereT.{u} ⊙ A[0]` with `A[0]` concentrated in degree zero -/

instance : Unique (𝔪 0 ⟶ 𝔪 0) := ⟨⟨𝟙 _⟩, fun f => finBij_zero_hom_eq_id f⟩

/-- `F₀A` is the free module `sphereT.{u} ⊙ A[0]` on `A[0] = seqFree.{u} 0 A`. -/
lemma freeZero_eq_freeModule (A : PtCGWH.{u}) :
    (freeSpectrum.{u} 0).obj A = freeModule sphereT.{u} ((seqFree.{u} 0).obj A) := rfl

end StableAdams.SectionedFibrationClassification.TopSp
