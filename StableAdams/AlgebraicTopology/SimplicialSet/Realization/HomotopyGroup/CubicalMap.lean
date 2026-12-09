module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularToCubical

@[expose] public section

/-!
# Based maps on cubical homotopy groups

For a continuous map `g : X → Y` and an equality `g x = y` of base points, postcomposition gives a
group homomorphism `cubicalMapHom g hg : π_N^□(X, x) →* π_N^□(Y, y)` on Mathlib's cubical
homotopy groups, functorial in `g`; an isomorphism of spaces gives a group isomorphism
(`cubicalMulEquiv`). The base-point equality is an argument so that maps whose base points agree
only propositionally can be compared.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace CubicalMap

variable {N : Type*} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x : X} {y : Y} {z : Z}

/-- Postcomposition of a cubical loop with a based map. -/
def loopMap (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨g.comp p.1, fun c hc => by
    change g (p c) = y
    exact (congrArg g (p.2 c hc)).trans hg⟩

@[simp] lemma loopMap_apply (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) (c : N → I) :
    loopMap g hg p c = g (p c) := rfl

/-- The map induced on cubical homotopy groups. -/
def cubicalMap (g : C(X, Y)) (hg : g x = y) : HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (loopMap g hg) fun _ _ h => h.comp_continuousMap g

lemma cubicalMap_mk (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) :
    cubicalMap g hg (Quotient.mk _ p : HomotopyGroup N X x) = Quotient.mk _ (loopMap g hg p) :=
  rfl

lemma cubicalMap_comp (g : C(X, Y)) (hg : g x = y) (k : C(Y, Z)) (hk : k y = z)
    (a : HomotopyGroup N X x) :
    cubicalMap k hk (cubicalMap g hg a) = cubicalMap (k.comp g) (by simp [hg, hk]) a := by
  induction a using Quotient.inductionOn
  rfl

lemma cubicalMap_congr {g g' : C(X, Y)} (h : g = g') (hg : g x = y)
    (a : HomotopyGroup N X x) :
    cubicalMap g hg a = cubicalMap g' (h ▸ hg) a := by
  subst h; rfl

lemma loopMap_const (g : C(X, Y)) (hg : g x = y) :
    loopMap g hg (GenLoop.const : Ω^ N X x) = GenLoop.const := by
  refine GenLoop.ext _ _ fun c => ?_
  rw [loopMap_apply, GenLoop.const_apply, GenLoop.const_apply, hg]

variable [DecidableEq N]

lemma loopMap_transAt (g : C(X, Y)) (hg : g x = y) (i : N) (p q : Ω^ N X x) :
    loopMap g hg (GenLoop.transAt i p q) = GenLoop.transAt i (loopMap g hg p) (loopMap g hg q) := by
  refine GenLoop.ext _ _ fun c => ?_
  rw [loopMap_apply, CubeComparison.transAt_apply, CubeComparison.transAt_apply]
  split_ifs <;> rfl

variable [Nonempty N]

/-- The induced group homomorphism. -/
def cubicalMapHom (g : C(X, Y)) (hg : g x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := cubicalMap g hg
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def, cubicalMap_mk, loopMap_const]
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        simp only [HomotopyGroup.mul_spec (i := Classical.arbitrary N), cubicalMap_mk,
          loopMap_transAt]
        rfl

@[simp] lemma cubicalMapHom_apply (g : C(X, Y)) (hg : g x = y) (a : HomotopyGroup N X x) :
    cubicalMapHom g hg a = cubicalMap g hg a := rfl

lemma cubicalMap_inv (g : C(X, Y)) (hg : g x = y) (a : HomotopyGroup N X x) :
    cubicalMap g hg a⁻¹ = (cubicalMap g hg a)⁻¹ :=
  map_inv (cubicalMapHom g hg) a

lemma cubicalMap_mul (g : C(X, Y)) (hg : g x = y) (a b : HomotopyGroup N X x) :
    cubicalMap g hg (a * b) = cubicalMap g hg a * cubicalMap g hg b :=
  map_mul (cubicalMapHom g hg) a b

/-- An isomorphism of spaces induces an isomorphism of cubical homotopy groups. -/
noncomputable def cubicalMulEquiv {T T' : TopCat.{u}} (e : T ≅ T') (t : T) :
    HomotopyGroup N T t ≃* HomotopyGroup N T' (e.hom t) where
  toFun := cubicalMap e.hom.hom rfl
  invFun := cubicalMap e.inv.hom (by simp)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun c => by simp)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun c => by simp)
  map_mul' := cubicalMap_mul e.hom.hom rfl

@[simp] lemma cubicalMulEquiv_apply {T T' : TopCat.{u}} (e : T ≅ T') (t : T)
    (a : HomotopyGroup N T t) : cubicalMulEquiv e t a = cubicalMap e.hom.hom rfl a := rfl

end CubicalMap

end StableAdams.ArithmeticFractureSquare.SimplicialModel
