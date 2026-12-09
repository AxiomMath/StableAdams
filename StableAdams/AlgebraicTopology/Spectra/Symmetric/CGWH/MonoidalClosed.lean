module

public import StableAdams.CategoryTheory.Monoidal.Mod.InternalHom
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.LevelwiseLimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSequenceTensor

@[expose] public section

/-!
# The closed symmetric monoidal category of symmetric spectra

Model: `TopSymSpectrum.{u} = Mod TopSymSeq.{u} sphere`.

The generic relative tensor product (`StableAdams.SectionedFibrationClassification.SymSp.RelSmash`) and module internal hom (`ModHom`) specialise to
symmetric spectra:

* `E ∧_sphereT.{u} D := coequalizer ((E ⊙ sphereT.{u}) ⊙ D ⇉ E ⊙ D)` (right action of `E` through the Day symmetry,
  left action of `D`), with unit the sphere (`Mod.regular`), braiding descended from the Day
  symmetry: `SymmetricCategory TopSymSpectrum.{u}`.
* `F_sphereT.{u}(D, E) := equalizer ([D, E] ⇉ [sphereT.{u} ⊙ D, E])` of Day internal homs:
  `MonoidalClosed TopSymSpectrum.{u}`.
* tensors with pointed simplicial sets `E ⊗ K := E ∧_sphereT.{u} F₀ K` and the mapping objects
  `Map(E, D) := F_sphereT.{u}(E, D)_0` (level zero of the mapping equalizer), with
  `E ⊗ - ⊣ Map(E, -)`.
-/

universe u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp.RelSmash StableAdams.SectionedFibrationClassification.SymSp.ModLim
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)


lemma preAct_eq (D E : TopSymSpectrum.{u}) :
    preAct sphereT.{u} D E = (pre (sm sphereT.{u} D.X)).app E.X := rfl

lemma postAct_eq (D E : TopSymSpectrum.{u}) :
    postAct sphereT.{u} D E = curry ((α_ sphereT.{u} D.X _).hom ≫ sphereT.{u} ◁ (ihom.ev D.X).app E.X ≫ sm sphereT.{u} E.X) := rfl

end StableAdams.SectionedFibrationClassification.TopSp
