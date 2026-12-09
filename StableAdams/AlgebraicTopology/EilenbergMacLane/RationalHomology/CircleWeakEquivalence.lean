module

import all TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open TauCeti
open scoped Topology.Homotopy
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.EM

theorem exists_weakEquivalence_circle {Z : Type} [TopologicalSpace Z] (h : IsKZ 1 Z) :
    ∃ f : C(Circle, Z), f.IsWeakHomotopyEquivalence := by
  obtain ⟨z, ⟨ez⟩⟩ := h.exists_mulEquiv_succ
  let e : FundamentalGroup Z z ≃* Multiplicative ℤ :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Z) (x := z)).symm.trans ez
  let a : FundamentalGroup Z z := e.symm (Multiplicative.ofAdd 1)
  let γ : Path z z := Quotient.out (FundamentalGroup.toPath a)
  let f : C(Circle, Z) := γ.toCircle
  have hf : f 1 = z := Path.toCircle_one γ
  have hmap : ∀ x : FundamentalGroup Circle 1,
      e (FundamentalGroup.mapOfEq f hf x) = Circle.fundamentalGroupMulEquiv 1 x := by
    suffices heq : (e.toMonoidHom.comp (FundamentalGroup.mapOfEq f hf)).comp
        (Circle.fundamentalGroupMulEquiv 1).symm.toMonoidHom = MonoidHom.id _ by
      intro x
      simpa using congrArg (· (Circle.fundamentalGroupMulEquiv 1 x)) heq
    refine MonoidHom.ext_mint ?_
    have hgen : (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) := by
      rw [MulEquiv.symm_apply_eq, Circle.fundamentalGroupMulEquiv_expLoop]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hgen,
      MonoidHom.id_apply]
    exact (congrArg e ((Circle.mapOfEq_toCircle_expLoop γ).trans
      (FundamentalGroup.fromPath_mk_out a))).trans (e.apply_symm_apply _)
  have hz : IsAspherical Z z :=
    ⟨h.pathConnectedSpace, fun n => h.subsingleton_pi (n + 2) (by omega) (by omega) z⟩
  refine ⟨f, ((IsAspherical.mk inferInstance fun _ => inferInstance).isWeakHomotopyEquivalence_iff hz hf).mpr ?_⟩
  constructor
  · intro x y hxy
    apply (Circle.fundamentalGroupMulEquiv 1).injective
    rw [← hmap x, ← hmap y, hxy]
  · intro y
    refine ⟨(Circle.fundamentalGroupMulEquiv 1).symm (e y), e.injective ?_⟩
    rw [hmap, MulEquiv.apply_symm_apply]

end StableAdams.OddSphereHomotopyType.Rational.EM
