module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Levels
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R = F_𝕊(F_1C, -)` preserves level-Kan spectra

* `isLevelKan_of_kan`: a spectrum all of whose levels are Kan complexes is level Kan (converse of
  `kanComplex_of_isLevelKan`);
* `ihomC_kan`: `Map_*(C, X)` is Kan for Kan `X` (`theta : Map_*(C, X) ≅ M(C, X)` and
  `PuncturedCellRetraction.kanComplex_mapObj`);
* **`R_isLevelKan`**: `R E` is level Kan for level-Kan `E` (`RLevelIso`).
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Kan levels give a level-Kan spectrum. -/
lemma isLevelKan_of_kan {E : SymmetricSpectrum}
    (h : ∀ n, SSet.KanComplex ((evSpectrum n).obj E).right) : IsLevelKan E := fun n => by
  have e : terminal.from ((evSpectrum n).obj E).right =
      ProjLevel.lev n (terminal.from E) ≫ terminal.from _ :=
    terminal.hom_ext _ _
  have hiso : IsIso (terminal.from ((ProjLevel.levF n).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal (isTerminal_lev_terminal n) terminalIsTerminal _
  have e' : ProjLevel.lev n (terminal.from E) =
      terminal.from ((evSpectrum n).obj E).right ≫
        inv (terminal.from ((ProjLevel.levF n).obj (⊤_ SymmetricSpectrum))) :=
    (IsIso.eq_comp_inv _).2 e.symm
  rw [e']
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (h n)) (MorphismProperty.rlp_of_isIso _ _)

/-- `Map_*(C, X)` is Kan for Kan `X`. -/
lemma ihomC_kan (X : PointedSSet.{0}) [SSet.KanComplex X.right] :
    SSet.KanComplex ((ihom PointedSSet.circle).obj X).right := by
  have : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj X)) :=
    ‹SSet.KanComplex X.right›
  have := StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.kanComplex_mapObj StableAdams.GammaSpaceHomotopyTheory.ptCircle (PointedSSet.toSimplicialPointed.obj X)
  have : IsIso (theta X) := isIso_theta X
  exact StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (asIso (theta X)).symm

/-- **`R` preserves level-Kan spectra.** -/
theorem R_isLevelKan {E : SymmetricSpectrum} (hE : IsLevelKan E) : IsLevelKan ((ihom F1C).obj E) :=
  isLevelKan_of_kan fun n => by
    have := kanComplex_of_isLevelKan hE (1 + n)
    have h2 : SSet.KanComplex ((Under.forget _).obj
        ((evSpectrum (1 + n) ⋙ ihom PointedSSet.circle).obj E)) :=
      ihomC_kan ((evSpectrum (1 + n)).obj E)
    exact StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso ((Under.forget _).mapIso ((RLevelIso n).app E)).symm

end StableAdams.ConnectiveComplexKTheory.SymStab
