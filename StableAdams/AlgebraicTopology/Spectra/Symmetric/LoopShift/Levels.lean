module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels of `R E = F_𝕊(F_1C, E)`

The first step of the `R^∞` shift calculus:
`R E = F_𝕊(F_1C, E)` (the internal hom of the closed structure on symmetric spectra) has the
free quotient formula `(R E)_n = M(C, E_{1+n})`.

* `leftR n : K ↦ F_1C ∧ F_n K` and `leftM n : K ↦ F_{1+n}(C ∧ K)`, with
  `leftR n ≅ leftM n` (`freeFreeIso 1 n C K`, natural in `K`);
* **`RLevelIso n : ihom (F_1C) ⋙ ev_n ≅ ev_{1+n} ⋙ ihom C`**, natural in `E`, by uniqueness of right
  adjoints (`(freeSpectrumAdj n).comp (ihom.adjunction (F_1C))` against
  `(ihom.adjunction C).comp (freeSpectrumAdj (1+n))`);
* **`R_levelW`**: `R` preserves level weak maps between level-Kan spectra (`ihom_map_weak`).
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `F_1C`. -/
noncomputable abbrev F1C : SymmetricSpectrum := (freeSpectrum 1).obj PointedSSet.circle

/-- `K ↦ F_1C ∧ F_n K`. -/
noncomputable abbrev leftR (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  freeSpectrum n ⋙ tensorLeft F1C

/-- `K ↦ F_{1+n}(C ∧ K)`. -/
noncomputable abbrev leftM (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  tensorLeft PointedSSet.circle ⋙ freeSpectrum (1 + n)

lemma leftIso_natural (n : ℕ) {K K' : PointedSSet.{0}} (j : K ⟶ K') :
    F1C ◁ (freeSpectrum n).map j ≫ (freeFreeIso 1 n PointedSSet.circle K').hom =
      (freeFreeIso 1 n PointedSSet.circle K).hom ≫ (freeSpectrum (1 + n)).map (PointedSSet.circle ◁ j) := by
  have h := freeFreeIso_natural 1 n (𝟙 PointedSSet.circle) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  exact h

/-- `F_1C ∧ F_n K ≅ F_{1+n}(C ∧ K)`, natural in `K`. -/
noncomputable def leftIso (n : ℕ) : leftR n ≅ leftM n :=
  NatIso.ofComponents (fun K => freeFreeIso 1 n PointedSSet.circle K)
    (fun j => leftIso_natural n j)

/-- `leftR n ⊣ ihom (F_1C) ⋙ ev_n`. -/
noncomputable def adjR (n : ℕ) : leftR n ⊣ ihom F1C ⋙ evSpectrum n :=
  (freeSpectrumAdj n).comp (ihom.adjunction F1C)

/-- `leftM n ⊣ ev_{1+n} ⋙ ihom C`. -/
noncomputable def adjM (n : ℕ) : leftM n ⊣ evSpectrum (1 + n) ⋙ ihom PointedSSet.circle :=
  (ihom.adjunction PointedSSet.circle).comp (freeSpectrumAdj (1 + n))

/-- **The free quotient formula `(F_𝕊(F_1C, E))_n ≅ M(C, E_{1+n})`, natural in `E`.** -/
noncomputable def RLevelIso (n : ℕ) :
    ihom F1C ⋙ evSpectrum n ≅ evSpectrum (1 + n) ⋙ ihom PointedSSet.circle :=
  Adjunction.rightAdjointUniq (adjR n) ((adjM n).ofNatIsoLeft (leftIso n).symm)

/-- **`R` preserves level weak maps between level-Kan spectra.** -/
theorem R_levelW {E F : SymmetricSpectrum} (q : E ⟶ F) (hE : IsLevelKan E) (hF : IsLevelKan F)
    (hq : levelW q) : levelW ((ihom F1C).map q) := fun n => by
  have := kanComplex_of_isLevelKan hE (1 + n)
  have := kanComplex_of_isLevelKan hF (1 + n)
  have : IsIso ((RLevelIso n).hom.app E).right := (Under.forget _).map_isIso ((RLevelIso n).hom.app E)
  have : IsIso ((RLevelIso n).hom.app F).right := (Under.forget _).map_isIso ((RLevelIso n).hom.app F)
  have hb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      ((ihom PointedSSet.circle).map ((evSpectrum (1 + n)).map q)).right :=
    ihom_map_weak PointedSSet.circle ((evSpectrum (1 + n)).map q) (hq (1 + n))
  have e := congrArg Under.Hom.right ((RLevelIso n).hom.naturality q)
  simp only [Functor.comp_map, Under.comp_right] at e
  have h1 := (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso
    ((RLevelIso n).hom.app E).right).comp hb
  rw [← e] at h1
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso ((RLevelIso n).hom.app F).right) h1

end StableAdams.ConnectiveComplexKTheory.SymStab
