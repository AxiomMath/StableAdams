module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChainNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Transported
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem enrChain_label_comp {P : FixedSmashData.{1}} {A : Type} [DecidableEq A] [LinearOrder A]
    {a₀ : A} {I : NatGrade A a₀} {q : ℕ} (F : (enrK P I).Level q)
    {a b c : Fin (q + 1)} (hab : a ≤ b) (hbc : b ≤ c) (S : RigidSubset A a₀) :
    (show FwdMor P I from KArrowCat.arr F a c (hab.trans hbc)).compLabel S =
      (show FwdMor P I from KArrowCat.arr F a b hab).compLabel S *
        (show FwdMor P I from KArrowCat.arr F b c hbc).compLabel S := by
  let f : a ⟶ b := homOfLE hab
  let g : b ⟶ c := homOfLE hbc
  have he : homOfLE (hab.trans hbc) = f ≫ g := Subsingleton.elim _ _
  change (show FwdMor P I from (F.map (homOfLE (hab.trans hbc))).val).compLabel S = _
  rw [he, F.map_comp]
  exact compLabel_comp _ _ ((F.map f).tgt_eq.trans (F.map g).src_eq.symm) S

theorem mayOperatorBarEnrObject_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) (a : Fin (q + 1)) (t : simplexParameter q) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    ((mayOperatorBarEnrChain X s j t).obj a).1 =
      MayObj.reindexObj d.toFun 0 ((mayOperatorBarEnrChain X s i t).obj a).1 := by
  intro d
  let e := mayEMapAt (selfEqDiscreteFixedSmash X).toKPermCat d
  have hd := congrArg (fun F : (mayOperatorBarCategory X s j).Level q ↦ F.obj a)
    (mayOperatorBarParamChain_advance X s h t)
  exact hd

theorem mayOperatorBarEnrArrow_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) (a b : Fin (q + 1)) (hab : a ≤ b)
    (t : simplexParameter q) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    (KArrowCat.arr (mayOperatorBarEnrChain X s j t) a b hab).1 =
      ((mayEMapAt (selfEqDiscreteFixedSmash X).toKPermCat d).morMap
        (KArrowCat.arr (mayOperatorBarParamChain X s i t) a b hab)) := by
  intro d
  let C := mayOperatorBarCategory X s j
  exact congrArg (fun F : C.Level q ↦ (F.map (homOfLE hab)).val)
    (mayOperatorBarParamChain_advance X s h t)

theorem mayOperatorBarEnrObject_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i a : Fin (r + 1)) (t : simplexParameter r) :
    ((mayOperatorBarEnrChain X ((mayOperatorBar X).map θ.op s) i t).obj a).1 =
      ((mayOperatorBarEnrChain X s (θ.toOrderHom i) (stdSimplex.map θ.toOrderHom t)).obj
        (θ.toOrderHom a)).1 := by
  exact congrArg (fun F ↦ F.obj a) (mayOperatorBarParamChain_restrict X θ s i t)

theorem mayOperatorBarEnrArrow_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i a b : Fin (r + 1)) (h : a ≤ b)
    (t : simplexParameter r) :
    (KArrowCat.arr (mayOperatorBarEnrChain X ((mayOperatorBar X).map θ.op s) i t) a b h).1 =
      (KArrowCat.arr
        (mayOperatorBarEnrChain X s (θ.toOrderHom i) (stdSimplex.map θ.toOrderHom t))
        (θ.toOrderHom a) (θ.toOrderHom b) (θ.toOrderHom.monotone h)).1 := by
  let C := mayOperatorBarCategory X s (θ.toOrderHom i)
  have he := congrArg (fun F : C.Level r ↦ (F.map (homOfLE h)).val)
    (mayOperatorBarParamChain_restrict X θ s i t)
  exact he

end StableAdams.EvenPicardSpectrum.MayRectification
