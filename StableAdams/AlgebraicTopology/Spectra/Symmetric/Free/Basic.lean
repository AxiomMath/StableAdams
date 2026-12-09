module

public import StableAdams.CategoryTheory.Monoidal.Mod.FreeModule
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Free symmetric spectra `F_n` and the level-`n` evaluation adjunction

Model: the symmetric spectra adapted from Tau Ceti,
`StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SymmetricSpectrum = Mod SymmetricSequence.{0} sphere`.

* `seqFree n : PointedSSet ⥤ SymmetricSequence` is the left adjoint of level-`n` evaluation of
  symmetric sequences: `(seqFree n K)_m = ∐_{Fin n ≃ Fin m} K`.
* `freeSpectrum n = seqFree n ⋙ freeModuleFunctor sphere` is the free symmetric spectrum
  `F_n`, left adjoint to level-`n` evaluation `evSpectrum n` of symmetric spectra.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

/-- Level-`n` evaluation of symmetric sequences. -/
noncomputable def evSeq (n : ℕ) : SymmetricSequence.{0} ⥤ PointedSSet.{0} :=
  (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor ⋙
    (evaluation _ _).obj (FiniteBijection.mk n)

@[simp] lemma evSeq_obj (n : ℕ) (E : SymmetricSequence.{0}) :
    (evSeq n).obj E = E.functor.obj (FiniteBijection.mk n) := rfl

/-- The free symmetric sequence on a pointed simplicial set in level `n`. -/
noncomputable def seqFree (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSequence.{0} :=
  evaluationLeftAdjoint PointedSSet.{0} (FiniteBijection.mk n) ⋙
    (DayFunctor.equiv FiniteBijection PointedSSet.{0}).inverse

lemma seqFree_obj_functor_obj (n : ℕ) (K : PointedSSet.{0}) (b : FiniteBijection) :
    ((seqFree n).obj K).functor.obj b = ∐ fun _ : FiniteBijection.mk n ⟶ b => K := rfl

/-- `seqFree n ⊣ evSeq n`. -/
noncomputable def seqFreeAdj (n : ℕ) : seqFree n ⊣ evSeq n :=
  (evaluationAdjunctionRight PointedSSet.{0} (FiniteBijection.mk n)).comp
    (DayFunctor.equiv FiniteBijection PointedSSet.{0}).symm.toAdjunction

/-- Level-`n` evaluation of symmetric spectra. -/
noncomputable def evSpectrum (n : ℕ) : SymmetricSpectrum ⥤ PointedSSet.{0} :=
  Mod.forget (D := SymmetricSequence.{0}) SymmetricSequence.sphere ⋙ evSeq n

/-- The free symmetric spectrum `F_n K = 𝕊 ⊗ (seqFree n K)`. -/
noncomputable def freeSpectrum (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  seqFree n ⋙ freeModuleFunctor SymmetricSequence.sphere

/-- The free-level adjunction `F_n ⊣ ev_n`. -/
noncomputable def freeSpectrumAdj (n : ℕ) : freeSpectrum n ⊣ evSpectrum n :=
  (seqFreeAdj n).comp (freeModuleAdjunction SymmetricSequence.sphere)

/-- The unit of `F_n ⊣ ev_n` is the inclusion of the degree-`n` generator: the identity
permutation summand followed by the sphere unit (the empty sphere tuple). -/
lemma freeSpectrumAdj_unit_app (n : ℕ) (K : PointedSSet.{0}) :
    (freeSpectrumAdj n).unit.app K =
      Sigma.ι (fun _ : FiniteBijection.mk n ⟶ FiniteBijection.mk n => K) (𝟙 _) ≫
        ((λ_ ((seqFree n).obj K)).inv ≫
          (MonObj.one : 𝟙_ _ ⟶ SymmetricSequence.sphere) ▷ (seqFree n).obj K).natTrans.app
            (FiniteBijection.mk n) := by
  rw [freeSpectrumAdj, Adjunction.comp_unit_app, freeModuleAdjunction_unit_app]
  simp [seqFreeAdj, evSeq]
  rfl

/-- Maps out of `F_n K` are determined by evaluation at the degree-`n` generator. -/
lemma freeSpectrumAdj_homEquiv (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum n).obj K ⟶ E) :
    (freeSpectrumAdj n).homEquiv K E f =
      (freeSpectrumAdj n).unit.app K ≫ f.hom.natTrans.app (FiniteBijection.mk n) :=
  Adjunction.homEquiv_unit _ _ _ _

/-- Smashing with an initial pointed simplicial set gives an initial object (closedness). -/
noncomputable def isInitialTensorLeft (X : PointedSSet.{0}) {I : PointedSSet.{0}}
    (hI : IsInitial I) : IsInitial (X ⊗ I) :=
  IsInitial.ofUniqueHom (fun Y => MonoidalClosed.uncurry (hI.to _))
    (fun Y f => by
      rw [← MonoidalClosed.uncurry_curry f]
      exact congrArg _ (hI.hom_ext _ _))

end StableAdams.SectionedFibrationClassification.SymSp
