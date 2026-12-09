module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockGrouping
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockQuotient
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
noncomputable section
universe u

namespace StableAdams.BlockQuotientDescent

variable (X : SmashPow.PtSSet.{u}) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n)

def blockOutput (s : Crd S) :
    C(Fobj (factors X I) (blockSubset d.toFun s.val.succ),
      (factors X (MonoidGamma.push d I)).Y s.val) :=
  ⟨fun x ↦ GradeTree.rankCast X
      (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s.val)).symm
      (blockQuotient d.toFun I.val s.val.succ d.map_zero (Fin.succ_ne_zero _) X x),
    (GradeTree.rankCast X
      (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s.val)).symm).continuous.comp
      (isQuotientMap_blockQuotient d.toFun I.val s.val.succ d.map_zero
        (Fin.succ_ne_zero _) X).continuous⟩

theorem isQuotientMap_blockOutput (s : Crd S) :
    IsQuotientMap (blockOutput X d I S s) :=
  (GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s.val)).symm).isQuotientMap.comp
    (isQuotientMap_blockQuotient d.toFun I.val s.val.succ d.map_zero
      (Fin.succ_ne_zero _) X)

def blockMapFun (x : Fobj (factors X I) (sourceSupport d S)) :
    Fobj (factors X (MonoidGamma.push d I)) S :=
  fun s ↦ blockOutput X d I S s (blockGrouping d S (factors X I) x s)

theorem isQuotientMap_blockMapFun : IsQuotientMap (blockMapFun X d I S) := by
  have h := isQuotientMap_finiteKPi
    (A := fun s : Crd S ↦ Fobj (factors X I) (blockSubset d.toFun s.val.succ))
    (B := fun s : Crd S ↦ (factors X (MonoidGamma.push d I)).Y s.val)
    (q := fun s ↦ blockOutput X d I S s)
    (fun s ↦ isQuotientMap_blockOutput X d I S s)
  exact h.comp (blockGrouping d S (factors X I)).isQuotientMap

def blockMap :
    C(Fobj (factors X I) (sourceSupport d S), Fobj (factors X (MonoidGamma.push d I)) S) :=
  ⟨blockMapFun X d I S, (isQuotientMap_blockMapFun X d I S).continuous⟩

theorem blockMap_apply (x : Fobj (factors X I) (sourceSupport d S)) (s : Crd S) :
    coord (factors X (MonoidGamma.push d I)) (blockMap X d I S x) s =
      GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s.val)).symm
        (blockQuotient d.toFun I.val s.val.succ d.map_zero (Fin.succ_ne_zero _) X
          (fun j ↦ coord (factors X I) x (blockSourceIndex d S s j))) := rfl

theorem isQuotientMap_blockMap : IsQuotientMap (blockMap X d I S) :=
  isQuotientMap_blockMapFun X d I S

end StableAdams.BlockQuotientDescent
