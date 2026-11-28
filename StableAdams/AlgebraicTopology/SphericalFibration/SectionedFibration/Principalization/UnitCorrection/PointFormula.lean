module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.TargetUnit
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateReindex
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SingletonBlock
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
open StableAdams.PrincipalizationPushforward
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

theorem rankCast_trans (X : SmashPow.PtSSet.{u}) {i j k : ℕ}
    (e : i = j) (f : j = k) (x : RV X i) :
    GradeTree.rankCast X f (GradeTree.rankCast X e x) =
      GradeTree.rankCast X (e.trans f) x := by
  subst j k
  rfl

theorem ptF_transport_eq (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    [LinearOrder A] {a₀ : A} (I : NatGrade A a₀) (c : ObCoordT P I)
    {T U : RigidSubset A a₀} (h : T = U) {k : ℕ}
    (e : mu I T = k) (f : mu I U = k) :
    (e ▸ PtF c T : P.V k) = f ▸ PtF c U := by
  subst U
  rfl

variable (X : SmashPow.PtSSet.{u}) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

theorem pullback_single_block (s : Fin n) :
    pullback d.toFun 0 (single ⟨s.succ, Fin.succ_ne_zero s⟩) =
      blockSubset d.toFun s.succ :=
  sourceSupport_singleton d s

theorem actual_point_formula (c : ObCoordT (selfEqFixedSmash X) (mayGrade I))
    (s : Fin n) :
    (coordinateObject (selfEqFixedSmash X) (mayGrade I)
      (mayGrade (MonoidGamma.push d I)) d.toFun rfl c).1
        ⟨s.succ, Fin.succ_ne_zero s⟩ =
      sv (outputUnit X d I s c.2).val
        (GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s)).symm
          (blockQuotient d.toFun I.val s.succ d.map_zero (Fin.succ_ne_zero s) X
            (blockTuple X d.toFun I.val s.succ c.1))) := by
  have h := vcoord_reindex (P := selfEqFixedSmash X) (I := mayGrade I)
    d.toFun (J := mayGrade (MonoidGamma.push d I)) rfl
    (show FwdOb (selfEqFixedSmash X) (mayGrade I) from fromSp
      (show ObSp (selfEqFixedSmash X) (mayGrade I) from c))
    ⟨s.succ, Fin.succ_ne_zero s⟩
  rw [toSp_fromSp] at h
  have h' := h.trans (ptF_transport_eq (selfEqFixedSmash X) (mayGrade I) c
    (pullback_single_block d s) _ (blockMu_eq_output X d I s))
  change (coordinateObject (selfEqFixedSmash X) (mayGrade I)
    (mayGrade (MonoidGamma.push d I)) d.toFun rfl c).1
      ⟨s.succ, Fin.succ_ne_zero s⟩ =
    (blockMu_eq_output X d I s) ▸ PtF c (blockSubset d.toFun s.succ) at h'
  rw [h', ← rankCast_eq_transport, blockPoint_storedUnit X d.toFun (mayGrade I)
    s.succ d.map_zero (Fin.succ_ne_zero s)]
  exact (castUnit_act X (blockMu_eq_output X d I s)
    (storedUnit (selfEqFixedSmash X) (mayGrade I) (blockSubset d.toFun s.succ) c.2)
    _).symm.trans
      (congrArg (sv (outputUnit X d I s c.2).val) (rankCast_trans X _ _ _))

end StableAdams.PrincipalizationUnitCorrection
