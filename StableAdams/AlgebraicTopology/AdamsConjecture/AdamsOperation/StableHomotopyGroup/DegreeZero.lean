module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.Classifier
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SequentialMappingCone.SequentialCone StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.AlgebraicPermutativeCategories

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

theorem stableHomotopyGroupHoMap_fixed_of_conj_fixed {R : Stable.{1}} (ψ : R ⟶ R) {S : Spectrum.{1}}
    (e : Ho.obj (R : Spectrum.{1}) ≅ Ho.obj S) (d : ℤ)
    (h : ∀ x, stableHomotopyGroupHoMap d (hoConjugate ψ e) x = x)
    (y : (R : Spectrum.{1}).stableHomotopyGroup d) :
    stableHomotopyGroupHoMap d (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) y = y := by
  have he := h (stableHomotopyGroupHoMap d e.hom y)
  erw [hoConjugate, stableHomotopyGroupHoMap_comp d e.inv _, stableHomotopyGroupHoMap_comp d (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) e.hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
  erw [stableHomotopyGroupHoMap_iso_inv_hom d e.symm] at he
  have hh := congrArg (stableHomotopyGroupHoMap d e.inv ·) he
  exact (stableHomotopyGroupHoMap_iso_inv_hom d e.symm _).symm.trans (hh.trans (stableHomotopyGroupHoMap_iso_inv_hom d e.symm y))

theorem fractureAdamsOperation_piZero_fixed (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (y : _) : stableHomotopyGroupHoMap 0 (Ho.map (fractureAdamsOperation p q : _ ⟶ _)) y = y := by
  obtain ⟨e,he,_⟩ := classicalRow_classifier p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
  exact stableHomotopyGroupHoMap_fixed_of_conj_fixed _ (fractureToKuIsoOfRow p q e) 0 (placConjAdams_piZero p q he) y

theorem placConjAdams_piZero_allSource (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (s : _) (x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0) :
    stableHomotopyGroupHoMap 0 (hoConjugate (fractureAdamsOperation p q) s) x = x := by
  simpa only [one_zsmul] using hoConjugate_stableGroup_zsmul (fractureAdamsOperation p q) s 0 1
    (fun y => (fractureAdamsOperation_piZero_fixed p q hpq y).trans (one_zsmul y).symm) x

end StableAdams.PLocalStableAdamsConjecture
