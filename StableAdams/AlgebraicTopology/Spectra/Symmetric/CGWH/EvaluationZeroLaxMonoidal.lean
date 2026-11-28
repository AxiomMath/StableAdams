module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.MonoidalClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrum
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LevelZeroLaxMonoidal

@[expose] public section

/-!
# Level-zero evaluation of symmetric spectra is lax symmetric monoidal

Model: `TopSymSpectrum.{u} = Mod TopSymSeq.{u} sphere` (universe zero).

* `RelSmash.forgetLaxBraided` (generic support): for a commutative monoid `R` in a symmetric
  monoidal category, the forgetful functor `Mod C R ⥤ C` is lax braided for the relative tensor
  product, with `ε = η_R : 𝟙 ⟶ R` and `μ = relπ : E ⊗ D ⟶ E ⊗_R D`.
* `evSeqZeroLaxBraided`: evaluation of symmetric sequences at `Fin 0` is lax braided for the Day
  convolution, with `ε = ν : S⁰ ⟶ 𝟙_0` and `μ = η_{X,Y}(0,0) : X_0 ∧ Y_0 ⟶ (X ⊙ Y)_0`.
* hence `evSpectrum.{u} 0 = Mod.forget ⋙ evSeq.{u} 0` is lax braided.
-/

universe v

universe u

open CategoryTheory MonoidalCategory Limits BraidedCategory

set_option linter.unusedSectionVars false


namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

lemma finBij_zero_hom_eq_id (f : 𝔪 0 ⟶ 𝔪 0) : f = 𝟙 _ :=
  Subsingleton.elim (α := 𝟙_ FiniteBijection ⟶ 𝟙_ FiniteBijection) _ _

end StableAdams.SectionedFibrationClassification.TopSp
