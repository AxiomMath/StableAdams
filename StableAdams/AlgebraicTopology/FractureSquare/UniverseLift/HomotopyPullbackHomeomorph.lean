module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import Std.Internal.Order.Automation
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open scoped Topology

variable {Y B C Y' B' C' : Type*}
  [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}

def hoPbHomeomorph (a : Y ≃ₜ Y') (b : B ≃ₜ B') (c : C ≃ₜ C')
    (hr : r'.comp (a : C(Y, Y')) = (b : C(B, B')).comp r)
    (hl : l'.comp (c : C(C, C')) = (b : C(B, B')).comp l) :
    hoPullback r l ≃ₜ hoPullback r' l' := by
  have hr' : r.comp (a.symm : C(Y', Y)) = (b.symm : C(B', B)).comp r' := by
    ext y
    apply b.injective
    have h := DFunLike.congr_fun hr (a.symm y)
    change r' (a (a.symm y)) = b (r (a.symm y)) at h
    change b (r (a.symm y)) = b (b.symm (r' y))
    rw [a.apply_symm_apply] at h
    rw [b.apply_symm_apply]
    exact h.symm
  have hl' : l.comp (c.symm : C(C', C)) = (b.symm : C(B', B)).comp l' := by
    ext x
    apply b.injective
    have h := DFunLike.congr_fun hl (c.symm x)
    change l' (c (c.symm x)) = b (l (c.symm x)) at h
    change b (l (c.symm x)) = b (b.symm (l' x))
    rw [c.apply_symm_apply] at h
    rw [b.apply_symm_apply]
    exact h.symm
  let f := hoPbMap (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) hr hl
  let g := hoPbMap (a.symm : C(Y', Y)) (b.symm : C(B', B)) (c.symm : C(C', C)) hr' hl'
  have hg : g.comp f = ContinuousMap.id _ := by
    have ha : (a.symm : C(Y', Y)).comp (a : C(Y, Y')) = ContinuousMap.id Y :=
      ContinuousMap.ext a.symm_apply_apply
    have hb : (b.symm : C(B', B)).comp (b : C(B, B')) = ContinuousMap.id B :=
      ContinuousMap.ext b.symm_apply_apply
    have hc : (c.symm : C(C', C)).comp (c : C(C, C')) = ContinuousMap.id C :=
      ContinuousMap.ext c.symm_apply_apply
    have sqr : r.comp ((a.symm : C(Y', Y)).comp (a : C(Y, Y'))) =
        ((b.symm : C(B', B)).comp (b : C(B, B'))).comp r := by simp only [ha, hb, ContinuousMap.comp_id, ContinuousMap.id_comp]
    have sql : l.comp ((c.symm : C(C', C)).comp (c : C(C, C'))) =
        ((b.symm : C(B', B)).comp (b : C(B, B'))).comp l := by simp only [hc, hb, ContinuousMap.comp_id, ContinuousMap.id_comp]
    exact (hoPbMap_comp _ _ _ hr hl _ _ _ hr' hl' sqr sql).trans
      ((hoPbMap_congr ha hb hc sqr sql rfl rfl).trans hoPbMap_id)
  have hf : f.comp g = ContinuousMap.id _ := by
    have ha : (a : C(Y, Y')).comp (a.symm : C(Y', Y)) = ContinuousMap.id Y' :=
      ContinuousMap.ext a.apply_symm_apply
    have hb : (b : C(B, B')).comp (b.symm : C(B', B)) = ContinuousMap.id B' :=
      ContinuousMap.ext b.apply_symm_apply
    have hc : (c : C(C, C')).comp (c.symm : C(C', C)) = ContinuousMap.id C' :=
      ContinuousMap.ext c.apply_symm_apply
    have sqr : r'.comp ((a : C(Y, Y')).comp (a.symm : C(Y', Y))) =
        ((b : C(B, B')).comp (b.symm : C(B', B))).comp r' := by simp only [ha, hb, ContinuousMap.comp_id, ContinuousMap.id_comp]
    have sql : l'.comp ((c : C(C, C')).comp (c.symm : C(C', C))) =
        ((b : C(B, B')).comp (b.symm : C(B', B))).comp l' := by simp only [hc, hb, ContinuousMap.comp_id, ContinuousMap.id_comp]
    exact (hoPbMap_comp _ _ _ hr' hl' _ _ _ hr hl sqr sql).trans
      ((hoPbMap_congr ha hb hc sqr sql rfl rfl).trans hoPbMap_id)
  exact {
    toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun hg
    right_inv := DFunLike.congr_fun hf
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

theorem hoPbHomeomorph_toContinuousMap (a : Y ≃ₜ Y') (b : B ≃ₜ B') (c : C ≃ₜ C')
    (hr : r'.comp (a : C(Y, Y')) = (b : C(B, B')).comp r)
    (hl : l'.comp (c : C(C, C')) = (b : C(B, B')).comp l) :
    (hoPbHomeomorph a b c hr hl : C(hoPullback r l, hoPullback r' l')) =
      hoPbMap (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) hr hl :=
  ContinuousMap.ext fun _ => rfl

end StableAdams.ArithmeticFractureSquare.ModP
