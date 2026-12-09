module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerve
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.SectionedFibrationClassification.InversePair
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

def coordinateAction (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    [LinearOrder A] {a₀ : A} (I : NatGrade A a₀) :
    KRightAction (ObCoordT P I) (LabCoordT P I) where
  act := actSp
  act_one := actSp_one
  act_mul := actSp_mul
  continuous_mul := by
    refine Continuous.prodMk (continuous_pi fun t ↦ ?_) (continuous_pi fun T ↦ ?_)
    · exact continuous_mul_fam (P := P) _
        ((continuous_apply t).comp (continuous_fst.comp
          (continuous_fst.comp continuous_kspace_val)))
        ((continuous_apply t).comp (continuous_fst.comp
          (continuous_snd.comp continuous_kspace_val)))
    · exact continuous_mulU (P := P) _
        ((continuous_apply T).comp (continuous_snd.comp
          (continuous_fst.comp continuous_kspace_val)))
        ((continuous_apply T).comp (continuous_snd.comp
          (continuous_snd.comp continuous_kspace_val)))
  continuous_act := continuous_kspace_val.comp (continuous_actObSp (P := P) (I := I))

end StableAdams.PrincipalizationUnitCorrection
