module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Inclusion
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev D := selfEqDiscrete X
private abbrev C := (selfEqDiscreteFixedSmash X).toKPermCat.toKArrowCat

private def projectLabel (k i : ℕ) (f : SM X i) : SM X k :=
  if h : i = k then castN h f else 1

private theorem projectLabel_one (k i : ℕ) : projectLabel X k i 1 = 1 := by
  by_cases h : i = k
  · subst i; simp [projectLabel]
  · simp [projectLabel,h]

private theorem projectLabel_mul (k i : ℕ) (f g : SM X i) :
    projectLabel X k i (f*g) = projectLabel X k i f * projectLabel X k i g := by
  by_cases h : i = k
  · subst i; simp [projectLabel]
  · simp [projectLabel,h]

private theorem continuous_projectLabel (k i : ℕ) : Continuous (projectLabel X k i) := by
  change Continuous (fun f => projectLabel X k i f)
  by_cases h : i = k
  · subst i; simp only [projectLabel, dite_eq_left, castN_rfl]; exact continuous_id
  · simpa [projectLabel,h] using (continuous_const : Continuous (fun _ : SM X i => (1 : SM X k)))

/-- Project onto the selected monoid and send every other component to its identity. -/
def selfEqRankMonoidRetraction (k : ℕ) :
    KArrowFunctor (C X) (selfEqRankMonoidAction X k).actionCat where
  obMap _ := PUnit.unit
  morMap f := (PUnit.unit, projectLabel X k f.1 (GradedData.mg f))
  continuous_obMap := continuous_const
  continuous_morMap := by
    apply continuous_sigma
    intro i
    exact continuous_toKSpace_of_cg (continuous_const.prodMk
      ((continuous_projectLabel X k i).comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := by
    exact congrArg (fun u : SM X k => (PUnit.unit, u)) (projectLabel_one X k a.1)
  morMap_comp f g h := by
    obtain ⟨i,f⟩ := f
    obtain ⟨j,g⟩ := g
    have hij : i = j := congrArg Sigma.fst h
    subst j
    exact congrArg (fun u : SM X k => (PUnit.unit, u)) (projectLabel_mul X k i f.2 g.2)

theorem selfEqRankMonoidInclusion_retraction (k : ℕ) :
    (selfEqRankMonoidInclusion X k).comp (selfEqRankMonoidRetraction X k) =
      KArrowFunctor.id _ := by
  apply kfunctor_ext
  · funext a
    change PUnit.unit = (a : PUnit.{2}); exact Subsingleton.elim _ _
  · funext f
    change (PUnit.unit, projectLabel X k k f.2) = (f.1, f.2)
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · change projectLabel X k k _ = _
      simp [projectLabel]

end StableAdams.EvenPicardSpectrum
