module

public import StableAdams.AlgebraicTopology.Localization.Spectra.DetectionCriterion
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.SumFormula
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FreeSemistable
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.AlgebraicPermutativeCategories.RankLocal.StableSum StableAdams.AlgebraicPermutativeCategories.RankLocal.LocCrit
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
private abbrev ordered (q : ℤ) {A B : SymmetricSpectrum} (f : A ⟶ B) :=
  ((piSeq q).map f).hom.toIntLinearMap

private theorem free_rep (q : ℤ) (K : PointedSSet.{0}) :
    Function.Bijective (ordered q (jRepη.app ((freeSpectrum 0).obj K))) := by
  let A := (freeSpectrum 0).obj K
  have := StableAdams.PLocalPicardGroup.CoefficientSign.isIso_piSeq_omegaRepη_free K q
  have := isIso_piSeq_of_levelW (omegaRepι_levelTrivMono A).2 q
  have e : (piSeq q).map (jRepη.app A) ≫ (piSeq q).map (omegaRepι.app A) =
      (piSeq q).map (omegaRepη.app A) := ((piSeq q).map_comp _ _).symm
  exact (ConcreteCategory.isIso_iff_bijective _).mp (IsIso.of_isIso_fac_right e)

theorem nativeFreeZeroCentralUnit_orderedLocalization (p : ℕ) [Fact p.Prime] (q : ℤ) (K : PtSSet.{0}) :
    IsLocalizedModule (Sp p) (ordered q (centralUnit p ((Lfree 0).obj K))) := by
  let A := (Lfree 0).obj K
  let f := jo p A
  have hloc := jo_true_loc p (asCofSpectrum K).property q
  have hJ : J.rlp (terminal.from (Lo p A)) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ (Lo_fib p A)
  let e := LinearEquiv.ofBijective (ordered q (jRepη.app A)) (free_rep q _)
  let d := LinearEquiv.ofBijective (ordered q (jRepη.app (Lo p A)))
    (piSeq_bij_of_WOmega_fib _ (jη_WOmega _) hJ (jRep_rlp _) q)
  have sq : ordered q f = d.symm.toLinearMap ∘ₗ tl q f ∘ₗ e.toLinearMap := by
    ext x
    apply d.injective
    change (piSeq q).map (jRepη.app _) ((piSeq q).map f x) = d (d.symm _)
    rw [LinearEquiv.apply_symm_apply]
    have he : (piSeq q).map f ≫ (piSeq q).map (jRepη.app _) =
        (piSeq q).map (jRepη.app _) ≫ (piSeq q).map (jRep.map f) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (piSeq q).map (jRepη.naturality f)
    exact ConcreteCategory.congr_hom he x
  change IsLocalizedModule (Sp p) (ordered q f)
  rw [sq]
  exact IsLocalizedModule.of_linearEquiv (Sp p) _ d.symm (hf :=
    IsLocalizedModule.of_linearEquiv_right (Sp p) (tl q f) e (hf := hloc))

end StableAdams.EvenPicardSpectrum.MayRectification
