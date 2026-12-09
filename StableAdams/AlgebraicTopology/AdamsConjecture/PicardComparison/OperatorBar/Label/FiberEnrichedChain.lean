module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ForwardChainAdvance
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Fiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Restriction
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayOperatorBarFiberSource_comp {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s k)).n) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
    let e := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let T := mayOperatorBarFiberTarget X s k j
    mayOperatorBarFiberSource X s k j = pullback d.toFun 0 (pullback e.toFun 0 T) := by
  intro d e T
  let g := mayOperatorBarAdvance X s (Fin.zero_le k)
  have hg : PicardOverBase.base.map g = d ≫ e :=
    (congrArg (fun f ↦ PicardOverBase.base.map f)
      (mayOperatorBarAdvance_comp X s (Fin.zero_le i) h)).trans (Functor.map_comp _ _ _)
  have heq : (PicardOverBase.base.map g).toFun = e.toFun ∘ d.toFun :=
    congrArg StableAdams.GammaSpaceHomotopyTheory.FinPt.Hom.toFun hg
  exact (congrArg (fun f ↦ pullback f 0 T) heq).trans
    (pullback_comp e.toFun e.map_zero T)

theorem mayOperatorBarFirstVertexFwdMor_target {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (t : simplexParameter q) :
    let J := toNG (mayOperatorBarGradeAt X s i)
    let E := mayOperatorBarEnrChain X s i t
    let f : FwdMor _ J := KArrowCat.arr E 0 i (Fin.zero_le i)
    f.tgtOb = E.obj i :=
  ((mayOperatorBarEnrChain X s i t).map (homOfLE (Fin.zero_le i))).tgt_eq

set_option maxHeartbeats 650000 in
theorem mayOperatorBarSecondFiberLabel {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (j : Fin (r + 1))
    (k : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom j))).n)
    (t : simplexParameter r) :
    let s' := (mayOperatorBar X).map θ.op s
    let i := θ.toOrderHom 0
    let i' := θ.toOrderHom j
    let h := θ.toOrderHom.monotone (Fin.zero_le j)
    let z := stdSimplex.map θ.toOrderHom t
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let I := toNG (mayOperatorBarGradeAt X s i)
    let J := toNG (mayOperatorBarGradeAt X s i')
    let hd : NatGrade.push d.toFun 0 I = J :=
      (congrArg (fun V ↦ toNG V) (mayOperatorBarGradeAt_advance X s h)).symm
    let T := mayOperatorBarFiberTarget X s i' k
    let S := pullback d.toFun 0 T
    let f : FwdMor _ I := KArrowCat.arr (mayOperatorBarEnrChain X s i z) 0 i (Fin.zero_le i)
    let g : FwdMor _ J := KArrowCat.arr (mayOperatorBarEnrChain X s i' z) i i' h
    HEq (mayOperatorBarFiberLabel X s' j k t) (transportedLabel S T (mu_pb d.toFun 0 hd T) f.tgtOb g) := by
  intro s' i i' h z d I J hd T S f g
  let e := mu_pb d.toFun 0 hd T
  have ht : f.tgtOb = (mayOperatorBarEnrChain X s i z).obj i :=
    mayOperatorBarFirstVertexFwdMor_target X s i z
  have hu := mayOperatorBarLabel_restrict X θ s j 0 j (Fin.zero_le j) t S T
    (mayOperatorBarFiberGrade X s' j k) e
  exact hu.trans (heq_of_eq (congrArg (fun a ↦ transportedLabel S T e a g) ht.symm))

private theorem transportedLabel_input_eq {P : FixedSmashData.{1}} {A B : Type}
    [DecidableEq A] [DecidableEq B] [LinearOrder A] [LinearOrder B]
    {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}
    {S S' : RigidSubset A a₀} (h : S = S') (T : RigidSubset B b₀)
    (e : mu I S = mu J T) (e' : mu I S' = mu J T) (a : EnrOb P I) (f : EnrMor P J) :
    transportedLabel S T e a f = transportedLabel S' T e' a f := by
  subst S'
  rfl

set_option maxHeartbeats 650000 in
theorem mayOperatorBarDirectFiberLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k) (t : simplexParameter q)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s k)).n) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
    let e := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let T := mayOperatorBarFiberTarget X s k j
    let S := pullback e.toFun 0 T
    let R := pullback d.toFun 0 S
    let I := toNG (mayOperatorBarGradeAt X s 0)
    let K := toNG (mayOperatorBarGradeAt X s k)
    ∀ hd : mu I R = mu K T,
      mayOperatorBarFiberLabel X s k j t =
        transportedLabel R T hd ((mayOperatorBarEnrChain X s 0 t).obj 0)
          (KArrowCat.arr (mayOperatorBarEnrChain X s k t) 0 k (Fin.zero_le k)) := by
  intro d e T S R I K hd
  exact transportedLabel_input_eq (mayOperatorBarFiberSource_comp X s h j) T
    (mayOperatorBarFiberGrade X s k j) hd _ _

end StableAdams.EvenPicardSpectrum.MayRectification
