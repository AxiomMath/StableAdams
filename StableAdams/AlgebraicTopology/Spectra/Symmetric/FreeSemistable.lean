module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.OmegaReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitUnitLevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitStableHomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free symmetric spectra are semistable

* **`isIso_piSeq_omegaRepη_free`**: for every pointed simplicial set `K`, the Kan-`Ω` reflection unit
  `omegaRepη : F₀K ⟶ omegaRep F₀K` induces isomorphisms on every ordered group `π_q^{seq}`.  A level-Kan
  replacement `j : F₀K ⟶ E` (`injLevel_replacement`) is level weak, the coprojection `E ⟶ R^∞E` is a naive
  isomorphism and `R^∞E` is a level-Kan `Ω`-spectrum (`RInfPiSeq`, `RInfFibrant`, applied to the level weak
  `j` itself), so `c = j ≫ ι` is a `π_*`-isomorphism in `W_Ω` into a `J`-fibrant spectrum; the actual
  naturality square of `omegaRepη` along `c` forces `π_q(omegaRepη_{F₀K})` to be invertible.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace StableAdams.PLocalPicardGroup.CoefficientSign

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp.Inj StableAdams.GammaSpaceHomotopyTheory

/-- **Free symmetric spectra are semistable**: the reflection unit of `F₀K` is a `π_*^{seq}`-isomorphism. -/
theorem isIso_piSeq_omegaRepη_free (K : PointedSSet.{0}) (q : ℤ) :
    IsIso ((piSeq q).map (omegaRepη.app ((freeSpectrum 0).obj K))) := by
  obtain ⟨E, j, -, hjw, hE⟩ := injLevel_replacement ((freeSpectrum 0).obj K)
  have hEK : IsLevelKan E := IsInjectiveFibrant.isLevelKan hE
  have hRK : IsLevelKan (RInf E) := RInfOmega.RInf_isLevelKan hEK
  have hRΩ : IsOmegaSpectrum (RInf E) := RInfFibrant.RInf_omega E K j hjw hEK
  let c : (freeSpectrum 0).obj K ⟶ RInf E := j ≫ rInfι E
  have hc : IsIso ((piSeq q).map c) := by
    rw [Functor.map_comp]
    have := isIso_piSeq_of_levelW hjw q
    have := RInfPiSeq.piSeq_rInfι_iso E q K j hjw hEK
    infer_instance
  have hcW : WOmega c :=
    WOmega.comp_mem _ _ (levelW_le_WOmega _ hjw) (RInfPiSeq.rInfι_WOmega E K j hjw hEK)
  have hB := isIso_piSeq_omegaRepη hRK hRΩ q
  have hC : IsIso ((piSeq q).map (omegaRep.map c)) := (WOmega_iff_piSeq_omegaRep c).1 hcW q
  have hsq := trueGroups_naturality c q
  have e : (piSeq q).map (omegaRepη.app ((freeSpectrum 0).obj K)) =
      ((piSeq q).map c ≫ (piSeq q).map (omegaRepη.app (RInf E))) ≫ inv ((piSeq q).map (omegaRep.map c)) := by
    rw [hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end StableAdams.PLocalPicardGroup.CoefficientSign
