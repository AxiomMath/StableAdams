module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.GammaSpaceComparison
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.UniversePolymorphic
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.FibrantObjects
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.OmegaSpectrum
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PositiveStableHomotopy
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Connective
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

variable (R : Type) [CommRing R]

def coefficientHRLevelIso (n : ℕ) :
    PtSSet.toSSet.obj ((forgetSeq.obj (coefficientSpectrum R)).E n) ≅
      PtSSet.toSSet.obj ((gammaSpace R).nabla.E n) :=
  PtSSet.toSSet.mapIso ((Spectrum.level n).mapIso (coefficientHRIso R))

instance coefficientLevelKan (n : ℕ) :
    SSet.KanComplex ((evSpectrum n).obj (coefficientSpectrum R)).right :=
  by
    have : SSet.KanComplex (PtSSet.toSSet.obj ((gammaSpace R).nabla.E n)) :=
      kanComplex_level R n
    exact Models.kanComplex_of_iso (coefficientHRLevelIso R n).symm

theorem coefficient_isLevelKan : IsLevelKan (coefficientSpectrum R) := by
  intro n
  have e : terminal.from ((evSpectrum n).obj (coefficientSpectrum R)).right =
      lev n (terminal.from (coefficientSpectrum R)) ≫ terminal.from _ :=
    terminal.hom_ext _ _
  have hiso : IsIso (terminal.from ((levF n).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal (isTerminal_lev_terminal n) terminalIsTerminal _
  have h : SSet.modelCategoryQuillen.J.rlp
      (terminal.from ((evSpectrum n).obj (coefficientSpectrum R)).right) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance
  rw [e] at h
  exact (MorphismProperty.cancel_right_of_respectsIso
    SSet.modelCategoryQuillen.J.rlp _ (terminal.from _)).1 h

theorem coefficient_isOmegaSpectrum : IsOmegaSpectrum (coefficientSpectrum R) := by
  apply SequentialStableModelStructure.isOmegaSpectrum_of_isLevelWeak (coefficientHRIso R).hom
  · intro n
    exact SSetW.isWeakEquivalence_of_isIso (coefficientHRLevelIso R n).hom
  · exact isOmegaSpectrum_HM R

theorem coefficient_jFibrant : J.rlp (terminal.from (coefficientSpectrum R)) :=
  (rlp_genJ_terminal_iff_omega _).2
    ⟨coefficient_isLevelKan R, coefficient_isOmegaSpectrum R⟩

def coefficientPiIso (q : ℤ) :
    (piSeq q).obj (coefficientSpectrum R) ≅
      (gammaSpace R).nabla.stableHomotopyGroup q :=
  (Spectrum.stableFunctor q).mapIso (coefficientHRIso R)

theorem coefficientPi_isZero (q : ℤ) (hq : q ≠ 0) :
    IsZero ((piSeq q).obj (coefficientSpectrum R)) := by
  apply IsZero.of_iso (Y := (gammaSpace R).nabla.stableHomotopyGroup q)
    (e := coefficientPiIso R q)
  rcases lt_or_gt_of_ne hq with h | h
  · exact isZero_stableHomotopyGroup_monoidGamma R q h
  · exact isZero_stableHomotopyGroup_gammaSpace_of_pos R q h

end StableAdams.EilenbergMacLaneRingSpectrum
