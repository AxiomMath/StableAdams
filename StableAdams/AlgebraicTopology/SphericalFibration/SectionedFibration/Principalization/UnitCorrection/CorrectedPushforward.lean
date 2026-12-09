module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.TargetUnit
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Membership
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.ActionContinuity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.BlockQuotientDescent
open StableAdams.PrincipalizationPushforward
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : IsSectioned X A)
  {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

def actualA (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n)
    (v : Fobj (factors X I) (sourceSupport d S)) :
    Fobj (factors X (MonoidGamma.push d I)) S :=
  actF (blockMap X d I S v) (correction X d I h)

def correctedPE (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) :
    PE (factors X (MonoidGamma.push d I))
      (sections A.X n (MonoidGamma.push d I)) :=
  actP (correctionInv X d I h) (rawPE A X hA d I p)

theorem correctedPE_apply (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) (S : RS n)
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    (nat (PtoNE _ _ (correctedPE A X hA d I h p))).val S y =
      (nat (PtoNE _ _ (rawPE A X hA d I p))).val S
        (actF y (correctionInv X d I h)) := rfl

theorem correctedPE_actualA (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) (S : RS n)
    (v : Fobj (factors X I) (sourceSupport d S)) :
    (nat (PtoNE _ _ (correctedPE A X hA d I h p))).val S
        (actualA X d I h S v) =
      structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat (PtoNE _ _ p)).val (sourceSupport d S) v) := by
  rw [correctedPE_apply, actualA, correction_cancel, rawPE_blockMap]

theorem continuous_correctedPE :
    Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace
      (HigherUnits (selfEqFixedSmash X) 0 (mayGrade I) ×
        PE (factors X I) (sections A.X m I)) ↦
      correctedPE A X hA d I
        (show HigherUnits (selfEqFixedSmash X) 0 (mayGrade I) ×
          PE (factors X I) (sections A.X m I) from z).1
        (show HigherUnits (selfEqFixedSmash X) 0 (mayGrade I) ×
          PE (factors X I) (sections A.X m I) from z).2 := by
  unfold correctedPE
  let H := HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)
  let P := PE (factors X I) (sections A.X m I)
  let P' := PE (factors X (MonoidGamma.push d I))
    (sections A.X n (MonoidGamma.push d I))
  let G' := GK (factors X (MonoidGamma.push d I))
  have hH₀ : Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (H × P) ↦
      (show H × P from z).1 :=
    continuous_fst.comp (continuous_kspace_val (Y := H × P))
  have hH : Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (H × P) ↦
      (show StableAdams.SectionedFibrationClassification.KSpace H from (show H × P from z).1) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
      (StableAdams.SectionedFibrationClassification.KSpace (H × P)) H _).1 hH₀
  have hG : Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (H × P) ↦
      correctionInv X d I (show H × P from z).1 :=
    (continuous_correctionInv X d I).comp hH
  have hP : Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (H × P) ↦
      rawPE A X hA d I (show H × P from z).2 :=
    (rawPE A X hA d I).continuous.comp
      (continuous_snd.comp (continuous_kspace_val (Y := H × P)))
  exact continuous_actP_family _ _ hG hP

end StableAdams.PrincipalizationUnitCorrection
