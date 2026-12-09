module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ForwardChainAdvance
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.BlockFormula
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.ReindexBlock
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.EnrichedChainNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayInverseBlockRanks {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B]
    [LinearOrder B] {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}
    (d : A → B) (h : NatGrade.push d b₀ I = J) (S : RigidSubset B b₀) :
    ((ordList S).map (fun s ↦ mu I (blk (a₀ := a₀) d b₀ s))).sum = mu I (pullback d b₀ S) := by
  have he : (ordList S).map (fun s ↦ mu I (blk (a₀ := a₀) d b₀ s)) =
      (ordList S).map (fun s : {s : B // s ≠ b₀} ↦ J s) :=
    List.map_congr_left fun s _ ↦ (mu_pb d b₀ h (single s)).trans (mu_single' s)
  rw [he]
  exact (mu_ordList S).symm.trans (mu_pb d b₀ h S).symm

theorem maySortedBlockGrade {P : FixedSmashData.{1}} {A B : Type} [DecidableEq A]
    [LinearOrder A] [Fintype A] [DecidableEq B] [LinearOrder B]
    {a₀ : A} {b₀ : B} (I : NatGrade A a₀) (d : A → B) (S : RigidSubset B b₀) :
    P.grade (StableAdams.SectionedFibrationClassification.Shuffle.tensorFam (ptFam (P := P) I)
      (flat (a₀ := a₀) d b₀ (ordList S))) = mu I (pullback d b₀ S) := by
  rw [FixedSmashData.grade_tensorFam]
  have he : (flat (a₀ := a₀) d b₀ (ordList S)).map (fun t ↦ P.grade (ptFam (P := P) I t)) =
      (flat (a₀ := a₀) d b₀ (ordList S)).map (fun t : {t : A // t ≠ a₀} ↦ I t) :=
    List.map_congr_left fun t _ ↦ grade_ptFam (P := P) t
  rw [he]
  exact ((flat_perm (d := d) S).map
    (fun t : {t : A // t ≠ a₀} ↦ I t)).sum_eq.trans (mu_ordList _).symm

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarLiteralCompLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k) (t : simplexParameter q)
    (T : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s k)).n + 1)) 0) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let hg : NatGrade.push d.toFun 0 (toNG (mayOperatorBarGradeAt X s i)) =
        toNG (mayOperatorBarGradeAt X s k) :=
      (congrArg (fun I ↦ toNG I) (mayOperatorBarGradeAt_advance X s h)).symm
    let F := mayOperatorBarEnrChain X s i t
    let G := mayOperatorBarEnrChain X s k t
    let f : FwdMor _ _ := KArrowCat.arr F 0 i (Fin.zero_le i)
    let g : FwdMor _ _ := KArrowCat.arr G i k h
    let fg : FwdMor _ _ := KArrowCat.arr G 0 k (Fin.zero_le k)
    fg.compLabel T = ((mu_pb d.toFun 0 hg T ▸ f.compLabel (pullback d.toFun 0 T))) * g.compLabel T := by
  intro d hg F G f g fg
  have he := enrChain_label_comp G (Fin.zero_le i) h T
  rw [mayOperatorBarEnrFwdMor_advance X s h 0 i (Fin.zero_le i) t] at he
  exact he.trans (congrArg (· * g.compLabel T) (compLabel_reindexMor' d.toFun 0 hg f T))

private theorem mcast_product_reindex {P : FixedSmashData.{1}} {i j k : ℕ} (e : i = j) (d : j = k)
    (f : P.M j) (g : P.M i) :
    mcast d (f * mcast e g) = mcast (e.trans d) (mcast e.symm f * g) := by
  subst j k
  rfl

def nativeFixedLabelMul (P : FixedSmashData.{1}) (n : ℕ) (f g : P.M n) : P.M n := f * g

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarSortedCompLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k) (t : simplexParameter q)
    (T : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s k)).n + 1)) 0) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
    let e := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let I := toNG (mayOperatorBarGradeAt X s 0)
    let J := toNG (mayOperatorBarGradeAt X s i)
    let K := toNG (mayOperatorBarGradeAt X s k)
    let hd : NatGrade.push d.toFun 0 I = J :=
      (congrArg (fun I ↦ toNG I) (mayOperatorBarGradeAt_advance X s (Fin.zero_le i))).symm
    let he : NatGrade.push e.toFun 0 J = K :=
      (congrArg (fun I ↦ toNG I) (mayOperatorBarGradeAt_advance X s h)).symm
    let S := pullback e.toFun 0 T
    let a : FwdOb _ I := (mayOperatorBarEnrChain X s 0 t).obj 0
    let f : FwdMor _ J := KArrowCat.arr (mayOperatorBarEnrChain X s i t) 0 i (Fin.zero_le i)
    let g : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) i k h
    let fg : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) 0 k (Fin.zero_le k)
    let e₀ : mu J S = mu I (pullback d.toFun 0 S) := (mu_pb d.toFun 0 hd S).symm
    let e₁ : mu K T = mu J S := (mu_pb e.toFun 0 he T).symm
    let mul := nativeFixedLabelMul (selfEqDiscreteFixedSmash X) (mu I (pullback d.toFun 0 S))
    mul (mcast (maySortedBlockGrade I d.toFun S) (sortLab (P := selfEqDiscreteFixedSmash X) d.toFun S))
      (mul (InvLabT a (pullback d.toFun 0 S)) (mcast (e₁.trans e₀) (fg.compLabel T))) =
    mul (mcast (mayInverseBlockRanks d.toFun hd S)
        (orderedLabel (fun l ↦ InvLabT a (blk d.toFun 0 l)) (ordList S)))
      (mul (mcast e₀ (mcast (mu_ordList S).symm (Gt (outCoord f).1 (ordList S))))
        (mul (mcast e₀ (InvLabT f.tgtOb S)) (mcast e₀ (mcast e₁ (g.compLabel T))))) := by
  intro d e I J K hd he S a f g fg e₀ e₁ mul
  have hf : f.srcOb = reindexOb' d.toFun 0 hd a := by
    have h₀ := ((mayOperatorBarEnrChain X s i t).map (homOfLE (Fin.zero_le i))).src_eq
    exact h₀.trans (mayOperatorBarEnrFwdOb_advance X s (Fin.zero_le i) 0 t)
  have h := nativeLabel_block_readout d.toFun hd a S f hf (mcast e₁ (g.compLabel T)) e₀
    (mayInverseBlockRanks d.toFun hd S) (maySortedBlockGrade I d.toFun S)
  have hfg : mcast e₀ (nativeFixedLabelMul (selfEqDiscreteFixedSmash X) (mu J S)
      (f.compLabel S) (mcast e₁ (g.compLabel T))) =
      mcast (e₁.trans e₀) (fg.compLabel T) :=
    (mcast_product_reindex e₁ e₀ _ _).trans
      (congrArg (mcast (e₁.trans e₀)) (mayOperatorBarLiteralCompLabel X s ‹i ≤ k› t T).symm)
  exact (congrArg (fun v ↦ mul (mcast (maySortedBlockGrade I d.toFun S) (sortLab d.toFun S))
    (mul (InvLabT a (pullback d.toFun 0 S)) v)) hfg.symm).trans h

end StableAdams.EvenPicardSpectrum.MayRectification
