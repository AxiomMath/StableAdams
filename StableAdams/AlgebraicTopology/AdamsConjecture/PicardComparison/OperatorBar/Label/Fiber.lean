module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Transported
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

def mayOperatorBarFiberTarget {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s i)).n + 1)) 0 :=
  single ⟨j.succ, Fin.succ_ne_zero j⟩

def mayOperatorBarFiberSource {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s 0)).n + 1)) 0 :=
  pullback (PicardOverBase.base.map (mayOperatorBarSkip X s i)).toFun 0
    (mayOperatorBarFiberTarget X s i j)

theorem mayOperatorBarFiberGrade {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    mu (toNG (mayOperatorBarGradeAt X s 0)) (mayOperatorBarFiberSource X s i j) =
      mu (toNG (mayOperatorBarGradeAt X s i)) (mayOperatorBarFiberTarget X s i j) := by
  let d := PicardOverBase.base.map (mayOperatorBarSkip X s i)
  let I := toNG (mayOperatorBarGradeAt X s 0)
  let J := toNG (mayOperatorBarGradeAt X s i)
  let j' : {t : Fin ((ULift.down (mayOperatorBarTagAt X s i)).n + 1) // t ≠ 0} :=
    ⟨j.succ, Fin.succ_ne_zero j⟩
  change mu I (pullback d.toFun 0 (single j')) = mu J (single j')
  calc
    _ = mu (NatGrade.push d.toFun 0 I) (single j') := mu_pullback d.toFun 0 I (single j')
    _ = NatGrade.push d.toFun 0 I j.succ := mu_single' j'
    _ = (MonoidGamma.push d (mayOperatorBarGradeAt X s 0)).1 j.succ := by
      have h := congrArg (fun V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _ ↦ V.1 j.succ) (extGrade_push d I)
      exact (extGrade_coe _ j').symm.trans h
    _ = J j.succ := congrArg (fun V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _ ↦ V.1 j.succ)
      (mayOperatorBarGradeAt_push X s i).symm
    _ = _ := (mu_single' j').symm

def mayOperatorBarFiberLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    C(simplexParameter q, SM X (mu (toNG (mayOperatorBarGradeAt X s i)) (mayOperatorBarFiberTarget X s i j))) :=
  mayOperatorBarLabel X s i 0 i (Fin.zero_le i)
    (mayOperatorBarFiberSource X s i j) (mayOperatorBarFiberTarget X s i j)
    (mayOperatorBarFiberGrade X s i j)

end StableAdams.EvenPicardSpectrum.MayRectification
