module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Based-homotopy invariance of induced maps on cubical homotopy groups

Based maps act on the cubical homotopy sets `HomotopyGroup N X x` by postcomposition
(`StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map`). Maps homotopic relative to the base
point induce the same map (`map_eq_of_homotopyRel`, `map_eq_of_homotopicRel`).
-/

open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.BasedHomotopyInvariance

variable {N : Type*} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x : X} {y : Y} {z : Z}

/-- A homotopy relative to the base point between based maps gives a homotopy relative to the
cube boundary between the postcomposed cubical loops. -/
def loopHomotopyRel {f g : C(X, Y)} (H : f.HomotopyRel g {x}) (hf : f x = y) (hg : g x = y)
    (p : Ω^ N X x) :
    ContinuousMap.HomotopyRel (StableAdams.CubicalRelativeHomotopy.GenLoop.map f hf p).1 (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg p).1
      (Cube.boundary N) where
  toFun q := H (q.1, p q.2)
  continuous_toFun := by fun_prop
  map_zero_left c := H.apply_zero (p c)
  map_one_left c := H.apply_one (p c)
  prop' t c hc := by
    change H (t, p c) = f (p c)
    rw [GenLoop.boundary p c hc]
    exact H.eq_fst t rfl

/-- **Based-homotopy invariance.** Maps homotopic relative to the base point induce the same map
on cubical homotopy sets. -/
theorem map_eq_of_homotopyRel {f g : C(X, Y)} (H : f.HomotopyRel g {x}) (hf : f x = y)
    (hg : g x = y) (a : HomotopyGroup N X x) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f hf a = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg a := by
  induction a using Quotient.inductionOn with
  | h p => exact Quotient.sound ⟨loopHomotopyRel H hf hg p⟩

theorem map_eq_of_homotopicRel {f g : C(X, Y)} (H : f.HomotopicRel g {x}) (hf : f x = y)
    (hg : g x = y) (a : HomotopyGroup N X x) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f hf a = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg a :=
  map_eq_of_homotopyRel H.some hf hg a

end StableAdams.ArithmeticFractureSquare.BasedHomotopyInvariance
