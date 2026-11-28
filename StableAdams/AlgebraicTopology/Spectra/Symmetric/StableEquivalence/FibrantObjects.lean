module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `W_Ω` on fibrant `Ω` representatives

For `J`-fibrant (level-Kan `Ω`) spectra `E`, `B` and any map `f : E ⟶ B`:
`f ∈ W_Ω ↔ f` is a level weak equivalence `↔` `f` induces isomorphisms on every naive group
`π_q^{seq} U(-)` (`WOmega_iff_levelW_of_rlp_terminal`, `WOmega_iff_piSeq_of_rlp_terminal`).
No semistability is assumed; on non-fibrant spectra the naive groups are not claimed to detect
`W_Ω`.
-/

open CategoryTheory Limits Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

/-- **A `W_Ω`-map between `J`-fibrant spectra is a level weak equivalence.** -/
theorem levelW_of_WOmega_of_rlp_terminal {E B : SymmetricSpectrum} (f : E ⟶ B) (hw : WOmega f)
    (hE : J.rlp (terminal.from E)) (hB : J.rlp (terminal.from B)) : levelW f := by
  obtain ⟨hEK, hEΩ⟩ := (rlp_genJ_terminal_iff_omega E).1 hE
  obtain ⟨hBK, hBΩ⟩ := (rlp_genJ_terminal_iff_omega B).1 hB
  obtain ⟨RE, jE, hjEm, hjEw, hRE⟩ := injLevel_replacement E
  obtain ⟨RB, jB, hjBm, hjBw, hRB⟩ := injLevel_replacement B
  have hREK : IsLevelKan RE := IsInjectiveFibrant.isLevelKan hRE
  have hRBK : IsLevelKan RB := IsInjectiveFibrant.isLevelKan hRB
  have hREΩ : IsOmegaSpectrum RE := (isOmegaSpectrum_iff_of_levelW jE hjEw hEK hREK).1 hEΩ
  have hRBΩ : IsOmegaSpectrum RB := (isOmegaSpectrum_iff_of_levelW jB hjBw hBK hRBK).1 hBΩ
  have hlift : HasLiftingProperty jE (terminal.from RB) := hRB jE ⟨hjEm, hjEw⟩
  have sq : CommSq (f ≫ jB) jE (terminal.from RB) (terminal.from RE) := ⟨terminal.hom_ext _ _⟩
  have hfac : jE ≫ sq.lift = f ≫ jB := sq.fac_left
  have hq'w : WOmega sq.lift := wOmega_of_fac hfac hjEw hjBw hw
  have hq'W : levelW sq.lift := levelW_of_bijective_mapπ₀ sq.lift
    (hq'w RE hRE hREK hREΩ).bijective_mapπ₀ (hq'w RB hRB hRBK hRBΩ).bijective_mapπ₀
  have : levelW (f ≫ jB) := by rw [← hfac]; exact levelW_comp hjEw hq'W
  exact levelW_of_comp_left hjBw this

/-- **On `J`-fibrant spectra, `W_Ω` is exactly the class of level weak equivalences.** -/
theorem WOmega_iff_levelW_of_rlp_terminal {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hE : J.rlp (terminal.from E)) (hB : J.rlp (terminal.from B)) : WOmega f ↔ levelW f :=
  ⟨fun hw => levelW_of_WOmega_of_rlp_terminal f hw hE hB, fun hl => levelW_le_WOmega _ hl⟩

/-- **On `J`-fibrant spectra, `W_Ω` is detected by the naive groups `π_q^{seq} U(-)`** (the
fibrant `Ω`-representative comparison of stable homotopy groups). -/
theorem WOmega_iff_piSeq_of_rlp_terminal {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hE : J.rlp (terminal.from E)) (hB : J.rlp (terminal.from B)) :
    WOmega f ↔ ∀ q : ℤ, IsIso ((piSeq q).map f) := by
  rw [WOmega_iff_levelW_of_rlp_terminal f hE hB]
  exact levelW_iff_piSeq_of_isOmegaSpectrum ((rlp_genJ_terminal_iff_omega E).1 hE).2
    ((rlp_genJ_terminal_iff_omega B).1 hB).2 f

end StableAdams.ConnectiveComplexKTheory.SymStab
