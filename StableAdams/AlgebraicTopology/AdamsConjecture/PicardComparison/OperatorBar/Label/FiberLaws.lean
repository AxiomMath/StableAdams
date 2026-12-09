module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Fiber
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.TransportedIdentity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

private theorem transportedLabel_ident_of_same {P : FixedSmashData.{1}} {A : Type}
    [DecidableEq A] [LinearOrder A] {a₀ : A} {I : NatGrade A a₀}
    (S T : RigidSubset A a₀) (h : mu I S = mu I T) (hs : S = T) (a : EnrOb P I) :
    transportedLabel S T h a ((enrK P I).ident a) = 1 := by
  subst S
  exact transportedLabel_ident T a

theorem mayOperatorBarSkip_zero {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarSkip X s 0 = 𝟙 _ := by
  have h : homOfLE (Fin.zero_le (0 : Fin (q + 1))) = 𝟙 (0 : Fin (q + 1)) := Subsingleton.elim _ _
  unfold mayOperatorBarSkip
  rw [h, s.map_id]
  rfl

theorem mayOperatorBarFiberSource_zero {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s 0)).n) :
    mayOperatorBarFiberSource X s 0 j = mayOperatorBarFiberTarget X s 0 j := by
  let b := mayOperatorBarTagAt X s 0
  have hm : PicardOverBase.base.map (mayOperatorBarSkip X s 0) = 𝟙 (PicardOverBase.base.obj b) :=
    (congrArg PicardOverBase.base.map (mayOperatorBarSkip_zero X s)).trans (CategoryTheory.Functor.map_id _ _)
  exact (congrArg (fun d : PicardOverBase.base.obj b ⟶ PicardOverBase.base.obj b ↦
    pullback d.toFun 0 (mayOperatorBarFiberTarget X s 0 j)) hm).trans (pullback_id _)

theorem mayOperatorBarFiberLabel_ident {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s 0)).n) (t : simplexParameter q) :
    mayOperatorBarFiberLabel X s 0 j t = 1 := by
  let F := mayOperatorBarEnrChain X s 0 t
  let T := mayOperatorBarFiberTarget X s 0 j
  have h : homOfLE (Fin.zero_le (0 : Fin (q + 1))) = 𝟙 (0 : Fin (q + 1)) := Subsingleton.elim _ _
  have ha : KArrowCat.arr F 0 0 (Fin.zero_le 0) =
      (mayOperatorBarEnrCategory X s 0).ident (F.obj 0) := by
    unfold KArrowCat.arr
    rw [h, F.map_id]
    rfl
  change transportedLabel (mayOperatorBarFiberSource X s 0 j) T _ (F.obj 0)
    (KArrowCat.arr F 0 0 _) = _
  rw [ha]
  exact transportedLabel_ident_of_same _ _ _ (mayOperatorBarFiberSource_zero X s j) _

theorem mayOperatorBarFiberLabel_unary {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (h : (ULift.down (mayOperatorBarTagAt X s 0)).n = 1) (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) (t : simplexParameter q) :
    mayOperatorBarFiberLabel X s i j t =
      (show FwdMor (selfEqDiscreteFixedSmash X) (toNG (mayOperatorBarGradeAt X s i)) from
        KArrowCat.arr (mayOperatorBarEnrChain X s i t) 0 i (Fin.zero_le i)).compLabel
          (mayOperatorBarFiberTarget X s i j) := by
  have hs : (mayOperatorBarFiberSource X s i j).deg ≤ 1 := by
    let S := mayOperatorBarFiberSource X s i j
    have hc := S.carrier.card_le_univ
    change (S.carrier.erase 0).card ≤ 1
    rw [Finset.card_erase_of_mem S.base_mem]
    have hc' : S.carrier.card ≤ (ULift.down (mayOperatorBarTagAt X s 0)).n + 1 := by
      simpa only [Fintype.card_fin] using hc
    exact Nat.sub_le_iff_le_add.mpr (hc'.trans (le_of_eq (congrArg (fun v : ℕ ↦ v + 1) h)))
  have ht : (mayOperatorBarFiberTarget X s i j).deg ≤ 1 := by
    rw [mayOperatorBarFiberTarget, deg_single]
  exact transportedLabel_singletons _ _ _ hs ht _ _

end StableAdams.EvenPicardSpectrum.MayRectification
