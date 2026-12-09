module

public import StableAdams.Topology.Homotopy.MappingTorus.VanKampen
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Integer orientation of the closed mapping torus

The collapse and the counterclockwise exponential identify the fundamental group with the
integers in such a way that increasing the interval coordinate gives `+1`.
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

private theorem homeoMapOfEq_bijective {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) {b : M} {d : N} (h : e b = d) :
    Function.Bijective (FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ h) := by
  subst d
  let g : C(M, N) := ⟨e, e.continuous⟩
  let i : C(N, M) := ⟨e.symm, e.symm.continuous⟩
  let F := FundamentalGroup.mapOfEq g (x := b) rfl
  let G := FundamentalGroup.mapOfEq i (e.symm_apply_apply b)
  have left : Function.LeftInverse G F := by
    intro p
    obtain ⟨p⟩ := p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change FundamentalGroup.mapOfEq i (e.symm_apply_apply b) (FundamentalGroup.mapOfEq g rfl _) = _
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      change FundamentalGroup.fromPath ⟦((p.map g.continuous).map i.continuous).cast
        (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm⟧ = FundamentalGroup.fromPath ⟦p⟧
      exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => e.symm_apply_apply (p t)))
  have right : Function.RightInverse G F := by
    intro p
    obtain ⟨p⟩ := p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change FundamentalGroup.mapOfEq g rfl (FundamentalGroup.mapOfEq i (e.symm_apply_apply b) _) = _
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      change FundamentalGroup.fromPath ⟦((p.map i.continuous).cast (e.symm_apply_apply b).symm
        (e.symm_apply_apply b).symm).map g.continuous⟧ = FundamentalGroup.fromPath ⟦p⟧
      exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => e.apply_symm_apply (p t)))
  exact ⟨left.injective, right.surjective⟩

private theorem intervalCircleHomeo_zero : intervalCircleHomeo (intervalQuot 0) = 1 := by
  rw [intervalCircleHomeo_apply]
  simp

private def circleMap : FundamentalGroup IntervalCircle (intervalQuot 0) ≃*
    FundamentalGroup Circle 1 :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq
    ⟨intervalCircleHomeo, intervalCircleHomeo.continuous⟩ intervalCircleHomeo_zero)
    (homeoMapOfEq_bijective intervalCircleHomeo intervalCircleHomeo_zero)

private theorem circleMap_positiveLoop :
    circleMap (FundamentalGroup.fromPath ⟦positiveLoop⟧) =
      FundamentalGroup.fromPath ⟦Circle.expLoop⟧ := by
  change FundamentalGroup.mapOfEq
    ⟨intervalCircleHomeo, intervalCircleHomeo.continuous⟩ intervalCircleHomeo_zero _ = _
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ⟦(positiveLoop.map intervalCircleHomeo.continuous).cast
    intervalCircleHomeo_zero.symm intervalCircleHomeo_zero.symm⟧ =
      FundamentalGroup.fromPath ⟦Circle.expLoop⟧
  exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    (Path.ext (funext fun t => (intervalCircleHomeo_apply t).trans (Circle.expLoop_apply t).symm))

variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

/-- The integer coordinate is induced by the literal collapse, with the counterclockwise
orientation on the circle. -/
def windingEquiv [SimplyConnectedSpace X] (x : X) :
    FundamentalGroup (Torus f) (vertex f x) ≃* Multiplicative ℤ :=
  (collapseFundamentalGroupEquiv f x).trans (circleMap.trans (Circle.fundamentalGroupMulEquiv 1))

/-- The positive loop has winding number `+1`, regardless of the closing path. -/
theorem windingEquiv_loop [SimplyConnectedSpace X] (x : X) (c : Path (f x) x) :
    windingEquiv f x (FundamentalGroup.fromPath ⟦loop f x c⟧) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [windingEquiv, MulEquiv.trans_apply, collapseFundamentalGroupEquiv_loop,
    MulEquiv.trans_apply, circleMap_positiveLoop]
  exact Circle.fundamentalGroupMulEquiv_expLoop

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
