/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitUnitLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable reflection of the symmetric sphere on naive stable groups

**`isIso_piSeq_stableUnit_unit`**: the stable small-object unit `𝟙 ⟶ Ls 𝟙` of the symmetric sphere
spectrum induces isomorphisms on every naive group `π_q^{seq} U(-)`.

No semistability is assumed. The comparison goes through the actual `R^∞` construction: for a level-Kan
replacement `j : 𝟙 ⟶ E` (`injLevel_replacement`), which receives the level weak map
`F₀S⁰ ≅ 𝟙 ⟶ E` (`freeZeroUnitIso`), the coprojection `E ⟶ R^∞E` is a naive isomorphism
(`RInfPiSeq.piSeq_rInfι_iso`) and `R^∞E` is a level-Kan `Ω`-spectrum (`RInfFibrant.RInf_omega`). The
stable unit is a stable trivial cofibration, so `j ≫ ι` extends along it to `w : Ls 𝟙 ⟶ R^∞E`, a `W_Ω`-map
between `J`-fibrant spectra, hence a level weak equivalence (`levelW_of_WOmega_of_rlp_terminal`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp.Inj

/-- **The stable unit of the sphere is a naive `π_*`-isomorphism.** -/
theorem isIso_piSeq_stableUnit_unit (q : ℤ) :
    IsIso ((piSeq q).map (stableUnit (𝟙_ SymmetricSpectrum))) := by
  obtain ⟨E, j, -, hjw, hE⟩ := injLevel_replacement (𝟙_ SymmetricSpectrum)
  have hEK : IsLevelKan E := IsInjectiveFibrant.isLevelKan hE
  have hf : levelW (freeZeroUnitIso.hom ≫ j) := levelW_comp (levelW_iso freeZeroUnitIso) hjw
  have hRK : IsLevelKan (RInf E) := RInfOmega.RInf_isLevelKan hEK
  have hRΩ : IsOmegaSpectrum (RInf E) := RInfFibrant.RInf_omega E _ _ hf hEK
  have hRJ : J.rlp (terminal.from (RInf E)) := (rlp_genJ_terminal_iff_omega _).2 ⟨hRK, hRΩ⟩
  let c : 𝟙_ SymmetricSpectrum ⟶ RInf E := j ≫ rInfι E
  have hc : IsIso ((piSeq q).map c) := by
    rw [Functor.map_comp]
    have := isIso_piSeq_of_levelW hjw q
    have := RInfPiSeq.piSeq_rInfι_iso E q _ _ hf hEK
    infer_instance
  have hcW : WOmega c := WOmega.comp_mem _ _ (levelW_le_WOmega _ hjw) (RInfPiSeq.rInfι_WOmega E _ _ hf hEK)
  let _ := stableModelStructure
  have hsu := stable_unit_reflection (𝟙_ SymmetricSpectrum)
  obtain ⟨hcof, hwe⟩ := (mem_trivialCofibrations_iff _).1 hsu.1
  have : IsFibrant (RInf E) := (isFibrant_iff _).2 ((fibration_iff _).2 hRJ)
  have : Fibration (terminal.from (RInf E)) := (isFibrant_iff _).1 inferInstance
  have sq : CommSq c (stableUnit (𝟙_ SymmetricSpectrum)) (terminal.from (RInf E))
      (terminal.from (Ls (𝟙_ SymmetricSpectrum))) := ⟨terminal.hom_ext _ _⟩
  have hw : WOmega sq.lift := by
    have h1 : WOmega (stableUnit (𝟙_ SymmetricSpectrum) ≫ sq.lift) := by rw [sq.fac_left]; exact hcW
    exact WOmega.of_precomp _ _ hsu.2.1 h1
  have hwl : levelW sq.lift := levelW_of_WOmega_of_rlp_terminal _ hw hsu.2.2.1 hRJ
  have hwi : IsIso ((piSeq q).map sq.lift) := isIso_piSeq_of_levelW hwl q
  have e : (piSeq q).map (stableUnit (𝟙_ SymmetricSpectrum)) = (piSeq q).map c ≫ inv ((piSeq q).map sq.lift) := by
    rw [IsIso.eq_comp_inv, ← Functor.map_comp, sq.fac_left]
  rw [e]
  infer_instance

end StableAdams.PLocalPicardGroup.LocalSphere
