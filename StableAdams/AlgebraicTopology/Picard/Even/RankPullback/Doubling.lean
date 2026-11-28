module

public import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

abbrev IsEvenRank (r : RankGroup) : Prop := Even (Multiplicative.toAdd r.down)

abbrev RankVec (S : FinPt) := Vec (Additive RankGroup) S
abbrev rankVertex (n : ℕ) (K : SimplexCategoryᵒᵖ) := (rankGammaTarget.obj.obj (FinPt.of n)).obj K

theorem hmEval_rankVec (v : RankVec (FinPt.of 1)) :
    GrouplikeOmegaSpectrum.hmEval RankGroup (π₀.mk (GrouplikeOmegaSpectrum.ofV RankGroup v)) = Additive.toMul (v.1 1) := by
  change Additive.toMul (GrouplikeOmegaSpectrum.evH RankGroup (π₀.mk (GrouplikeOmegaSpectrum.ofV RankGroup v))) = _
  exact (congrArg (fun a ↦ Additive.toMul (GrouplikeOmegaSpectrum.evH RankGroup a))
    (GrouplikeOmegaSpectrum.hmCls_eq RankGroup (GrouplikeOmegaSpectrum.ofV RankGroup v))).trans
    (congrArg Additive.toMul (GrouplikeOmegaSpectrum.evH_hmCls RankGroup (v.1 1)))

theorem doubleRankVec_succ (n : ℕ) (K : SimplexCategoryᵒᵖ) (v : rankVertex n K) (i : Fin n) :
    (((doubleGamma.hom.app (FinPt.of n)).app K).toFun v).1 i.succ =
      Additive.ofMul (doubleDegree (Additive.toMul (v.1 i.succ))) := by
  let F := GrouplikeOmegaSpectrum.hmSp RankGroup
  let h := doubleDegree.comp (GrouplikeOmegaSpectrum.hmEval RankGroup)
  have hφ := GrouplikeOmegaSpectrum.phiFun_succ F h (FinPt.of n) K v i
  have h0 : GrouplikeOmegaSpectrum.hmEval RankGroup (ComponentMonoidGroupCompletion.piAct F (FinPt.proj n i) (GrouplikeOmegaSpectrum.cls F (K := K) v)) =
      Additive.toMul (v.1 i.succ) :=
    (hmEval_rankVec (push (FinPt.proj n i) v)).trans
      (congrArg Additive.toMul (push_proj_one (Additive RankGroup) n i v))
  exact hφ.trans (congrArg (fun a : RankGroup ↦ Additive.ofMul (doubleDegree a)) h0)

theorem doubleDegree_injective : Function.Injective doubleDegree := by
  intro a b h
  let a' : ℤ := Multiplicative.toAdd a.down
  let b' : ℤ := Multiplicative.toAdd b.down
  have ha : a = ULift.up (Multiplicative.ofAdd a') := rfl
  have hb : b = ULift.up (Multiplicative.ofAdd b') := rfl
  have h2 := (congrArg doubleDegree ha).symm.trans (h.trans (congrArg doubleDegree hb))
  rw [doubleDegree_integer, doubleDegree_integer] at h2
  have h' : 2 * a' = 2 * b' := congrArg (fun z : RankGroup ↦ Multiplicative.toAdd z.down) h2
  have he : a' = b' := by omega
  exact ha.trans ((congrArg (fun z : ℤ ↦ ULift.up (Multiplicative.ofAdd z)) he).trans hb.symm)

theorem doubleGamma_app_injective (S : FinPt) (K : SimplexCategoryᵒᵖ) :
    Function.Injective ((doubleGamma.hom.app S).app K).toFun := by
  obtain ⟨n⟩ := S
  intro a b h
  apply Subtype.ext
  funext j
  refine Fin.cases (a.2.trans b.2.symm) (fun i => ?_) j
  have e := congrArg (fun v : RankVec (FinPt.of n) ↦ v.1 i.succ) h
  have he := (doubleRankVec_succ n K a i).symm.trans (e.trans (doubleRankVec_succ n K b i))
  exact congrArg Additive.ofMul (doubleDegree_injective (congrArg Additive.toMul he))

theorem doubleGamma_app_range {n : ℕ} {K : SimplexCategoryᵒᵖ} (v : rankVertex n K)
    (h : ∀ i : Fin n, IsEvenRank (Additive.toMul (v.1 i.succ))) :
    ∃ w : rankVertex n K, ((doubleGamma.hom.app (FinPt.of n)).app K).toFun w = v := by
  let r (i : Fin n) : ℤ := (h i).choose
  let w : RankVec (FinPt.of n) :=
    ⟨fun j ↦ if hj : j = 0 then 0 else Additive.ofMul
      (ULift.up (Multiplicative.ofAdd (r (j.pred hj)))), by simp⟩
  refine ⟨w, Subtype.ext (funext fun j ↦ ?_)⟩
  refine Fin.cases
    ((((doubleGamma.hom.app (FinPt.of n)).app K).toFun w).2.trans v.2.symm)
    (fun i ↦ ?_) j
  have hw : w.1 i.succ = Additive.ofMul (ULift.up (Multiplicative.ofAdd (r i))) := by
    simp [w]
  exact (doubleRankVec_succ n K w i).trans
    ((congrArg (fun a : Additive RankGroup ↦ Additive.ofMul (doubleDegree (Additive.toMul a))) hw).trans
      ((congrArg Additive.ofMul (doubleDegree_integer (r i))).trans
        (congrArg (fun z : ℤ ↦ Additive.ofMul (ULift.up (Multiplicative.ofAdd z)))
          ((h i).choose_spec.trans (two_mul (r i)).symm)).symm))

end StableAdams.EvenPicardSpectrum.MayRectification
