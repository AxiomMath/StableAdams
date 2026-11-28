module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `W_{J_p}` on `J_p`-fibrant spectra

For `J_p`-fibrant `E`, `B` and `f : E ⟶ B`: `f ∈ W_{J_p} ↔` level weak `↔` naive `π_*`
isomorphism.
-/

open CategoryTheory Limits Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

theorem levelW_of_WJp_of_rlp_terminal (p : ℕ) {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hw : WJp p f) (hE : (Jp p).rlp (terminal.from E)) (hB : (Jp p).rlp (terminal.from B)) :
    levelW f := by
  have hJE : J.rlp (terminal.from E) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ hE
  have hJB : J.rlp (terminal.from B) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ hB
  obtain ⟨hEK, -⟩ := (rlp_genJ_terminal_iff_omega E).1 hJE
  obtain ⟨hBK, -⟩ := (rlp_genJ_terminal_iff_omega B).1 hJB
  obtain ⟨RE, jE, hjEm, hjEw, hRE⟩ := injLevel_replacement E
  obtain ⟨RB, jB, hjBm, hjBw, hRB⟩ := injLevel_replacement B
  have hREK : IsLevelKan RE := IsInjectiveFibrant.isLevelKan hRE
  have hRBK : IsLevelKan RB := IsInjectiveFibrant.isLevelKan hRB
  have hREp := (rlp_genJp_terminal_iff_of_levelW p jE hjEw hEK hREK).1 hE
  have hRBp := (rlp_genJp_terminal_iff_of_levelW p jB hjBw hBK hRBK).1 hB
  have hlift : HasLiftingProperty jE (terminal.from RB) := hRB jE ⟨hjEm, hjEw⟩
  have sq : CommSq (f ≫ jB) jE (terminal.from RB) (terminal.from RE) := ⟨terminal.hom_ext _ _⟩
  have hfac : jE ≫ sq.lift = f ≫ jB := sq.fac_left
  have hq'w : WJp p sq.lift := wJp_of_fac hfac hjEw hjBw hw
  have hq'W : levelW sq.lift := levelW_of_bijective_mapπ₀ sq.lift
    (hq'w RE hRE hREp).bijective_mapπ₀ (hq'w RB hRB hRBp).bijective_mapπ₀
  have : levelW (f ≫ jB) := by rw [← hfac]; exact levelW_comp hjEw hq'W
  exact levelW_of_comp_left hjBw this

/-- Level weak maps lie in `W_{J_p}`. -/
theorem levelW_le_WJp (p : ℕ) : levelW ≤ WJp p := fun _ _ f hf Z hZ _ =>
  injLevel_map_invariance Z hZ f hf

theorem WJp_iff_levelW_of_rlp_terminal (p : ℕ) {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hE : (Jp p).rlp (terminal.from E)) (hB : (Jp p).rlp (terminal.from B)) :
    WJp p f ↔ levelW f :=
  ⟨fun hw => levelW_of_WJp_of_rlp_terminal p f hw hE hB, fun hl => levelW_le_WJp p _ hl⟩

theorem WJp_iff_piSeq_of_rlp_terminal (p : ℕ) {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hE : (Jp p).rlp (terminal.from E)) (hB : (Jp p).rlp (terminal.from B)) :
    WJp p f ↔ ∀ q : ℤ, IsIso ((piSeq q).map f) := by
  rw [WJp_iff_levelW_of_rlp_terminal p f hE hB]
  exact levelW_iff_piSeq_of_isOmegaSpectrum
    ((rlp_genJ_terminal_iff_omega E).1 (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hE)).2
    ((rlp_genJ_terminal_iff_omega B).1 (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hB)).2 f

end StableAdams.ConnectiveComplexKTheory.SymStab
