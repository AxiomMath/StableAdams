module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.OnePointEdge
import Mathlib.Tactic.Basify
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.EvenPicardSpectrum.MayRectification CategoryTheory Simplicial Opposite

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem rigidFinTwo_eq_bot {S : RigidSubset (Fin 2) 0} (h : (1 : Fin 2) ∉ S.carrier) :
    S = ⊥ := by
  obtain ⟨c, hc⟩ := S
  have hcb : c = {0} := by
    ext x
    fin_cases x
    · simpa using hc
    · simpa using h
  subst hcb
  rfl

/-- Disjoint rigid subsets of a two-point set: one of them is the bottom subset. -/
theorem rigidFinTwo_disj_bot {S T : RigidSubset (Fin 2) 0} (h : S.Disj T) : S = ⊥ ∨ T = ⊥ := by
  by_cases hS : (1 : Fin 2) ∈ S.carrier
  · right
    apply rigidFinTwo_eq_bot
    intro hT
    have hm : (1 : Fin 2) ∈ S.carrier ∩ T.carrier := Finset.mem_inter.2 ⟨hS, hT⟩
    rw [show S.carrier ∩ T.carrier = {0} from h] at hm
    simp at hm
  · exact Or.inl (rigidFinTwo_eq_bot hS)

theorem mayUnary_src_eq_tgt (X : PtSSet.{1}) (e : (mayUnaryCategory X).Mor) :
    (mayUnaryCategory X).src e = (mayUnaryCategory X).tgt e := by
  change StableAdams.SectionedFibrationClassification.MayArr.src e = StableAdams.SectionedFibrationClassification.MayArr.tgt e
  have hob : ∀ S, (StableAdams.SectionedFibrationClassification.MayArr.src e).ob S = (StableAdams.SectionedFibrationClassification.MayArr.tgt e).ob S := by
    intro S
    have m := e.hom.app S
    exact m.2.symm.trans (Eq.trans rfl m.3)
  refine MayObj.ext' hob ?_
  intro S T h
  rcases rigidFinTwo_disj_bot h with rfl | rfl
  · rw [MayObj.cmp_bot_left, MayObj.cmp_bot_left]
    simp
  · rw [MayObj.cmp_bot_right, MayObj.cmp_bot_right]
    simp

end StableAdams.EvenPicardSpectrum.MayRectification
