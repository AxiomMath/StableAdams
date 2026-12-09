module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Fiber
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem orderedFiberRanks_sum {n m : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of n ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)
    (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (j : Fin m) :
    ((fibL (fun i : Fin n ↦ d.toFun i.succ) j.succ).map (fun i ↦ I.1 i.succ)).sum =
      (MonoidGamma.push d I).1 j.succ := by
  classical
  let l := fibL (fun i : Fin n ↦ d.toFun i.succ) j.succ
  let f := fun i : Fin n ↦ I.1 i.succ
  have hl : l.Nodup := nodup_fibL _ _
  have hf : l.toFinset = Finset.univ.filter (fun i : Fin n ↦ d.toFun i.succ = j.succ) := by
    ext i
    simp [l, mem_fibL]
  change (l.map f).sum = _
  rw [← List.sum_toFinset f hl, hf]
  simp only [MonoidGamma.push, Fin.succ_ne_zero, ↓reduceDIte, Finset.sum_filter, f]
  rw [Fin.sum_univ_succ]
  simp [I.2]

variable (X : PtSSet.{1})

def mayOperatorBarFiberRanks {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) : List ℕ :=
  ((fibL (fun k ↦ (PicardOverBase.base.map (mayOperatorBarSkip X s i)).toFun k.succ) j.succ).map
    (fun k ↦ (mayOperatorBarGrade X s).1 k.succ))

theorem mayOperatorBarFiberRanks_sum {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    (mayOperatorBarFiberRanks X s i j).sum =
      mu (toNG (mayOperatorBarGradeAt X s i)) (mayOperatorBarFiberTarget X s i j) := by
  calc
    _ = (MonoidGamma.push (PicardOverBase.base.map (mayOperatorBarSkip X s i))
        (mayOperatorBarGrade X s)).1 j.succ := orderedFiberRanks_sum _ _ _
    _ = (mayOperatorBarGradeAt X s i).1 j.succ :=
      congrArg (fun V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _ ↦ V.1 j.succ) (mayOperatorBarGradeAt_push X s i).symm
    _ = _ := (mu_single' ⟨j.succ, Fin.succ_ne_zero j⟩).symm

end StableAdams.EvenPicardSpectrum.MayRectification
