module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Inclusion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev P := (selfEqDiscreteFixedSmash X).toKPermCat
private abbrev C := (selfEqRankMonoidAction X k).actionCat
private abbrev F := (selfEqRankMonoidInclusion X k).comp (sigOne (P X))

def selfEqRankMonoidInversePairFunctor : KArrowFunctor (C X k) (mayEnrK (P X) (Fin 2) 0) where
  obMap := (F X k).obMap
  morMap := (F X k).morMap
  continuous_obMap := (continuous_const (y := (show KMayEnrTop (P X) (Fin 2) 0 from (F X k).obMap PUnit.unit))).congr (fun x => by cases x; rfl)
  continuous_morMap := by
    let := (C X k).cgMor
    refine continuous_toMayEnrArrTop _ ?_ ?_ fun S => (StableAdams.ConnectiveComplexKTheory.MayGamma.continuous_cv S).comp (F X k).continuous_morMap
    · exact (continuous_const (y := (show KMayEnrTop (P X) (Fin 2) 0 from (F X k).obMap PUnit.unit))).congr
        fun f => ((F X k).src_morMap f).symm
    · exact (continuous_const (y := (show KMayEnrTop (P X) (Fin 2) 0 from (F X k).obMap PUnit.unit))).congr
        fun f => ((F X k).tgt_morMap f).symm
  src_morMap := (F X k).src_morMap
  tgt_morMap := (F X k).tgt_morMap
  morMap_ident := (F X k).morMap_ident
  morMap_comp := (F X k).morMap_comp

theorem selfEqRankMonoidInversePairFunctor_forget :
    (selfEqRankMonoidInversePairFunctor X k).comp (WMay (P X) (Fin 2) 0) = F X k :=
  kfunctor_ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem selfEqRankMonoidInversePairFunctor_sing :
    (selfEqRankMonoidInversePairFunctor X k).singNerveMap ≫ (WMay (P X) (Fin 2) 0).singNerveMap =
      (selfEqRankMonoidInclusion X k).singNerveMap ≫ (sigOne (P X)).singNerveMap :=
  ((KArrowFunctor.singNerveMap_comp _ _).symm.trans (congrArg KArrowFunctor.singNerveMap
    (selfEqRankMonoidInversePairFunctor_forget X k))).trans (KArrowFunctor.singNerveMap_comp _ _)

end StableAdams.EvenPicardSpectrum.MayRectification
