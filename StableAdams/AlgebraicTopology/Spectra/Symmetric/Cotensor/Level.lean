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
# The levels of the cotensor `[F_aK, E]`

* **`cotLevelIso a K n : ihom (F_aK) ⋙ ev_n ≅ ev_{a+n} ⋙ ihom K`**, natural in `E`, by uniqueness of
  right adjoints (`F_aK ∧ F_n L ≅ F_{a+n}(K ∧ L)`, `freeFreeIso`), generalizing `RLevelIso`;
* **`cot_levelW`**: `[F_aK, -]` preserves level weak maps between level-Kan spectra
  (`ihom_map_weak`).
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `L ↦ F_aK ∧ F_n L`. -/
noncomputable abbrev cLeftR (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  freeSpectrum n ⋙ tensorLeft ((freeSpectrum a).obj K)

/-- `L ↦ F_{a+n}(K ∧ L)`. -/
noncomputable abbrev cLeftM (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  tensorLeft K ⋙ freeSpectrum (a + n)

lemma cLeftIso_natural (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) {L L' : PointedSSet.{0}} (j : L ⟶ L') :
    (freeSpectrum a).obj K ◁ (freeSpectrum n).map j ≫ (freeFreeIso a n K L').hom =
      (freeFreeIso a n K L).hom ≫ (freeSpectrum (a + n)).map (K ◁ j) := by
  have h := freeFreeIso_natural a n (𝟙 K) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  exact h

/-- `F_aK ∧ F_n L ≅ F_{a+n}(K ∧ L)`, natural in `L`. -/
noncomputable def cLeftIso (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) : cLeftR a K n ≅ cLeftM a K n :=
  NatIso.ofComponents (fun L => freeFreeIso a n K L) (fun j => cLeftIso_natural a K n j)

/-- **The level formula `[F_aK, E]_n ≅ Map_*(K, E_{a+n})`, natural in `E`.** -/
noncomputable def cotLevelIso (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) :
    ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n ≅ evSpectrum (a + n) ⋙ ihom K :=
  Adjunction.rightAdjointUniq ((freeSpectrumAdj n).comp (ihom.adjunction ((freeSpectrum a).obj K)))
    (((ihom.adjunction K).comp (freeSpectrumAdj (a + n))).ofNatIsoLeft (cLeftIso a K n).symm)

/-- **`[F_aK, -]` preserves level weak maps between level-Kan spectra.** -/
theorem cot_levelW (a : ℕ) (K : PointedSSet.{0}) {E F : SymmetricSpectrum} (q : E ⟶ F)
    (hE : IsLevelKan E) (hF : IsLevelKan F) (hq : levelW q) :
    levelW ((ihom ((freeSpectrum a).obj K)).map q) := fun n => by
  have := kanComplex_of_isLevelKan hE (a + n)
  have := kanComplex_of_isLevelKan hF (a + n)
  have : IsIso ((cotLevelIso a K n).hom.app E).right :=
    (Under.forget _).map_isIso ((cotLevelIso a K n).hom.app E)
  have : IsIso ((cotLevelIso a K n).hom.app F).right :=
    (Under.forget _).map_isIso ((cotLevelIso a K n).hom.app F)
  have hb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((ihom K).map ((evSpectrum (a + n)).map q)).right :=
    ihom_map_weak K ((evSpectrum (a + n)).map q) (hq (a + n))
  have e := congrArg Under.Hom.right ((cotLevelIso a K n).hom.naturality q)
  simp only [Functor.comp_map, Under.comp_right] at e
  have h1 := (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso
    ((cotLevelIso a K n).hom.app E).right).comp hb
  rw [← e] at h1
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso ((cotLevelIso a K n).hom.app F).right) h1

end StableAdams.ConnectiveComplexKTheory.SymStab
