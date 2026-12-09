module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Fiber
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberLaws
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev S := zeroRS 1

private theorem compLabel_eq_of_grade {P : FixedSmashData.{1}} {I J : NatGrade (Fin 2) 0}
    (h : I = J) (f : FwdMor P I) (f' : FwdMor P J) (he : f.1 = f'.1)
    (T : RigidSubset (Fin 2) 0) : HEq (f.compLabel T) (f'.compLabel T) := by
  cases h
  cases Subtype.ext he
  rfl

private theorem single_compLabel {P : FixedSmashData.{1}} {I : NatGrade (Fin 2) 0}
    (f : FwdMor P I) (j : {t : Fin 2 // t ≠ 0}) :
    HEq (f.compLabel (single j)) ((outCoord f).1 j) := by
  exact (eqRec_heq _ _).trans (eqRec_heq _ _).symm

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev P := selfEqFixedSmash X
private abbrev Q := selfEqDiscreteFixedSmash X

theorem mayF4BarGrade :
    mayOperatorBarGradeAt X (mayF4BarEdge X J g) 1 = J := by
  change (mayGradedE (Q X)).grade 1 d₁ (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)) = J
  rw [← mayF4EnrichedEmbed]
  exact ((mayEmbE (Q X) 1 J S).app d₁
    (((rigHomKE (selfEqProj X)).φ 1 J S).app d₁ (mayF4RigidSimplex X J g))).2

theorem mayF4BarFiberLabel (j : Fin 1) (t : simplexParameter 1) :
    HEq (mayOperatorBarFiberLabel X (mayF4BarEdge X J g) 1 j t)
      (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩) := by
  let s := mayF4BarEdge X J g
  let T := single ⟨j.succ, Fin.succ_ne_zero j⟩
  let f : FwdMor (Q X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG (mayOperatorBarGradeAt X s 1)) :=
    KArrowCat.arr (mayOperatorBarEnrChain X s 1 t) 0 1 (by decide)
  let e : FwdMor (Q X) (mayGrade J) := (mayF4ProjectedRigidArrow X J g).1
  let w : FwdMor (P X) (mayGrade J) := (forwardFrameArrow X J g).1
  have h : StableAdams.ConnectiveComplexKTheory.MayGamma.toNG (mayOperatorBarGradeAt X s 1) = mayGrade J :=
    congrArg StableAdams.ConnectiveComplexKTheory.MayGamma.toNG (mayF4BarGrade X J g)
  have he : f.1 = e.1 := mayF4BarParamArrow X J g t
  have hlabel : f.compLabel T = mayOperatorBarFiberLabel X s 1 j t :=
    (mayOperatorBarFiberLabel_unary X s rfl 1 j t).symm
  have hs : e.compLabel T = w.compLabel T :=
    compLabel_pushMor (selfEqProj X) w T
  exact (heq_of_eq hlabel.symm).trans ((compLabel_eq_of_grade h f e he T).trans
    ((heq_of_eq hs).trans ((single_compLabel w _).trans
      (heq_of_eq (congrFun (forwardFrameArrow_label X J g) _)))))

end StableAdams.EvenPicardSpectrum.MayRectification
