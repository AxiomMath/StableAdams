module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.Basic
public import StableAdams.CategoryTheory.Monoidal.Mod.FreeModule
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import StableAdams.Topology.Category.CGWH.Pointed.Colimits
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Free symmetric spectra `F_n` and the level-`n` evaluation adjunction

Model:
`StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.TopSymSpectrum.{u} = Mod TopSymSeq.{u} sphere`.

* `seqFree n : PointedSSet ⥤ SymmetricSequence` is the left adjoint of level-`n` evaluation of
  symmetric sequences: `(seqFree n K)_m = ∐_{Fin n ≃ Fin m} K`.
* `freeSpectrum n = seqFree n ⋙ freeModuleFunctor sphere` is the free symmetric spectrum
  `F_n`, left adjoint to level-`n` evaluation `evSpectrum n` of symmetric spectra.
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor freeModuleAdjunction freeModuleHomEquiv freeModuleAdjunction_unit_app freeModule_X freeModObj freeModObj_smul freeModuleFunctor_map_hom)
open scoped DayFunctor

/-- The free symmetric sequence on a pointed simplicial set in level `n`. -/
noncomputable def seqFree (n : ℕ) : PtCGWH.{u} ⥤ TopSymSeq.{u} :=
  evaluationLeftAdjoint PtCGWH.{u} (FiniteBijection.mk n) ⋙
    (DayFunctor.equiv FiniteBijection PtCGWH.{u}).inverse

lemma seqFree_obj_functor_obj (n : ℕ) (K : PtCGWH.{u}) (b : FiniteBijection) :
    ((seqFree n).obj K).functor.obj b = ∐ fun _ : FiniteBijection.mk n ⟶ b => K := rfl

/-- The free symmetric spectrum `F_n K = 𝕊 ⊗ (seqFree n K)`. -/
noncomputable def freeSpectrum (n : ℕ) : PtCGWH.{u} ⥤ TopSymSpectrum.{u} :=
  seqFree n ⋙ freeModuleFunctor sphereT.{u}

end StableAdams.SectionedFibrationClassification.TopSp
