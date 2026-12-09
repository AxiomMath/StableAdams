module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.BlockQuotientWord
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

abbrev HigherUnits (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    (a₀ : A) (I : NatGrade A a₀) :=
  ∀ T : InversePair.Higher A a₀, UnitsP (P.M (InversePair.mu I T.1))

def storedUnit (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    {a₀ : A} (I : NatGrade A a₀) (T : RigidSubset A a₀)
    (h : HigherUnits P a₀ I) : UnitsP (P.M (InversePair.mu I T)) :=
  if hT : 2 ≤ T.deg then h ⟨T, hT⟩ else 1

theorem continuous_storedUnit (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    {a₀ : A} (I : NatGrade A a₀) (T : RigidSubset A a₀) :
    Continuous (storedUnit P I T) := by
  unfold storedUnit
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem ptF_storedUnit (P : FixedSmashData.{u}) {A : Type} [DecidableEq A]
    [LinearOrder A] {a₀ : A} (I : NatGrade A a₀)
    (c : InversePair.ObCoordT P I) (T : RigidSubset A a₀) :
    InversePair.PtF c T =
      P.act _ ((InversePair.mu_ordList T).symm ▸ InversePair.Wpt c.1
        (ordList T)) (storedUnit P I T c.2).val := by
  classical
  unfold InversePair.PtF storedUnit
  split_ifs
  · rfl
  · exact (P.act_one _ _).symm

theorem rankCast_eq_transport (X : SmashPow.PtSSet.{u}) {i j : ℕ} (e : i = j)
    (x : RV X i) : GradeTree.rankCast X e x = e ▸ x := by
  subst j
  rfl

theorem blockPoint_storedUnit (X : SmashPow.PtSSet.{u}) {n m : ℕ}
    (d : Fin (n + 1) → Fin (m + 1)) (I : NatGrade (Fin (n + 1)) 0)
    (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)
    (c : InversePair.ObCoordT (selfEqFixedSmash X) I) :
    InversePair.PtF c (blockSubset d s) =
      sv (storedUnit (selfEqFixedSmash X) I (blockSubset d s) c.2).val
        (GradeTree.rankCast X (blockSum_eq_mu X d I s hd hs)
          (blockQuotient d I.val s hd hs X (blockTuple X d I.val s c.1))) := by
  rw [ptF_storedUnit]
  change sv _ _ = sv _ _
  apply congrArg (sv _)
  exact (rankCast_eq_transport X _ _).symm.trans
    (blockQuotient_point_formula X d I s hd hs c.1).symm

end StableAdams.PrincipalizationUnitCorrection
