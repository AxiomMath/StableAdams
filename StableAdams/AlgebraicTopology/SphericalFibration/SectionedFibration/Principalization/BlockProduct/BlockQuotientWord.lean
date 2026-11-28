module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.BlockTensor
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.WordPoint
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.OrderedTreeTensor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

def mayGrade {m : ℕ} (I : Vec m) : NatGrade (Fin (m + 1)) 0 := ⟨I.val, I.property⟩

theorem mayGrade_push {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    NatGrade.push d.toFun 0 (mayGrade I) = mayGrade (MonoidGamma.push d I) := rfl

variable (X : SmashPow.PtSSet.{u}) {n m : ℕ}
  (d : Fin (n + 1) → Fin (m + 1)) (I : NatGrade (Fin (n + 1)) 0)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)

theorem blockQuotient_wpt
    (v : ∀ a : {a : Fin (n + 1) // a ≠ 0}, RV X (I a.val)) :
    (⟨∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a,
      blockQuotient d I.val s hd hs X (blockTuple X d I.val s v)⟩ : GV X) =
    ⟨((ordList (blockSubset d s)).map
        (fun a : {a : Fin (n + 1) // a ≠ 0} ↦ I a.val)).sum,
      InversePair.Wpt (P := selfEqFixedSmash X) (I := I)
        v (ordList (blockSubset d s))⟩ :=
  (blockQuotient_list X d I.val s hd hs v).trans
    (mayWpt_listTensor X I v _).symm

include X hd hs in
theorem blockSum_eq_mu :
    (∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) =
      InversePair.mu I (blockSubset d s) :=
  (congrArg Sigma.fst (blockQuotient_wpt X d I s hd hs
    (fun a ↦ rpt X (I a.val)))).trans (InversePair.mu_ordList _).symm

theorem sigma_eq_rankCast {i j : ℕ} {x : RV X i} {y : RV X j}
    (h : (⟨i, x⟩ : GV X) = ⟨j, y⟩) (e : i = j) :
    GradeTree.rankCast X e x = y := by
  subst j
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem blockQuotient_point_formula
    (v : ∀ a : {a : Fin (n + 1) // a ≠ 0}, RV X (I a.val)) :
    GradeTree.rankCast X (blockSum_eq_mu X d I s hd hs)
      (blockQuotient d I.val s hd hs X (blockTuple X d I.val s v)) =
    GradeTree.rankCast X (InversePair.mu_ordList (I := I) (blockSubset d s)).symm
      (InversePair.Wpt (P := selfEqFixedSmash X) (I := I)
        v (ordList (blockSubset d s))) :=
  sigma_eq_rankCast X ((blockQuotient_wpt X d I s hd hs v).trans
    (sigma_rankCast X (InversePair.mu_ordList (I := I) (blockSubset d s)).symm _).symm) _

end StableAdams.PrincipalizationUnitCorrection
