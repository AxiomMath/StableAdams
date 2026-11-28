module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.BlockComparison
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.SectionedSmashFibration
noncomputable section
universe u

namespace StableAdams.BlockQuotientDescent

variable {n m : ℕ} (d : Fin (n + 1) → Fin (m + 1)) (I : Fin (n + 1) → ℕ)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)
  (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})

theorem isQuotientMap_blockTensor
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) :
    IsQuotientMap (blockTensor d I s hd hs hp X) := by
  letI := blockPos_nonempty d I s hd hs hp
  let e := (finiteOrderedHomeo X (fun j : BlockPos d I s ↦ I j.val.val.succ)
    (blockPos_grade_pos d I s)).trans (GradeTree.rankCast X (blockPos_grade_sum d I s hd hs))
  have hq := e.isQuotientMap.comp
    ((isQuotientMap_quot_mk (r := collapseRel
      (fun v : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : BlockPos d I s, RV X (I j.val.val.succ)) ↦
        Fat (rankFamily X (fun j : BlockPos d I s ↦ I j.val.val.succ)) v))).comp
      (positiveCoordinates (blockSubset d s) (blockPositive d I s)
        (realizedFactors X (fun i ↦ I i.succ)) (block_zero_factor d I s X)).isQuotientMap)
  have he : blockTensor d I s hd hs hp X =
      fun x ↦ e (Flat.mk (F := rankFamily X (fun j : BlockPos d I s ↦ I j.val.val.succ))
        (positiveCoordinates (blockSubset d s) (blockPositive d I s)
          (realizedFactors X (fun i ↦ I i.succ)) (block_zero_factor d I s X) x)) := by
    funext x
    exact (congrArg (GradeTree.rankCast X (blockPos_grade_sum d I s hd hs))
      (finiteOrderedHomeo_mk X (fun j : BlockPos d I s ↦ I j.val.val.succ)
        (blockPos_grade_pos d I s)
        (fun j ↦ coord (realizedFactors X (fun i ↦ I i.succ)) x j.val))).symm
  rw [he]
  exact hq

def blockQuotient (x : Fobj (realizedFactors X (fun i ↦ I i.succ)) (blockSubset d s)) :
    RV X (∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) :=
  if hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a then
    blockTensor d I s hd hs hp X x
  else rpt X _

theorem blockQuotient_positive
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) :
    blockQuotient d I s hd hs X = blockTensor d I s hd hs hp X := by
  funext x
  simp only [blockQuotient, dite_eq_left hp]

theorem blockQuotient_zero
    (hz : ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a = 0) :
    blockQuotient d I s hd hs X = fun _ ↦ rpt X _ := by
  funext x
  simp only [blockQuotient, hz, lt_self_iff_false, dite_false]

theorem isQuotientMap_blockQuotient :
    IsQuotientMap (blockQuotient d I s hd hs X) := by
  by_cases hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a
  · rw [blockQuotient_positive d I s hd hs X hp]
    exact isQuotientMap_blockTensor d I s hd hs X hp
  · have hz : (∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) = 0 :=
      Nat.eq_zero_of_not_pos hp
    rw [blockQuotient_zero d I s hd hs X hz]
    letI : Subsingleton (RV X (∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a)) := by
      rw [hz]
      exact subsingleton_RV_zero
    exact IsQuotientMap.of_inverse
      (f := fun _ ↦ ptF (realizedFactors X (fun i ↦ I i.succ)) (blockSubset d s))
      continuous_const continuous_const (fun _ ↦ Subsingleton.elim _ _)

end StableAdams.BlockQuotientDescent
