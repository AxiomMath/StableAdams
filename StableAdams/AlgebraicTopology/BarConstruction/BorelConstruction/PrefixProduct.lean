module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerveOperators
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.PrefixProduct
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Interval labels of a continuous right action and prefix products

For a continuous right action `a : ContRightAction X G` of a group, and the nerve `X × Gⁿ` of its
action category:

* `pprod_eq_prefixProd`: the partial products `pprod` are the prefix products
  `StableAdams.AlgebraicPermutativeCategories.prefixProd`. Both are fixed by their zero and successor equations;
* `underlyingRightAction a : RightActData X G`, the bare action. It is a separate object from
  `ContRightAction`; the two `act_mul` conventions are opposite;
* `label_toLevel`: `a.label (a.toLevel p) i j h = P_i⁻¹ P_j` for every interval `i ≤ j`,
  including degree zero and empty intervals;
* `prefixOperatorContract`: `a.ofLevel (θ^* F) = nerveOp θ (a.ofLevel F)` for every simplicial
  operator `θ`, repeated vertices included. It rests on `ContRightAction.ofLevel_levelMap`;
* `prefixProd_map`, `nerveOp_equivariant`: transport of prefix products and nerve operators along
  a group homomorphism of labels and an equivariant map of states.
-/

noncomputable section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.SectionedFibrationClassification Simplicial

namespace StableAdams.ConnectiveComplexKTheory.TopReal

universe u

section Transport

variable {H H' S S' : Type*} [Group H] [Group H']

/-- **Prefix products are preserved by group homomorphisms.** -/
theorem prefixProd_map (e : H →* H') {r : ℕ} (g : Fin r → H) (m : Fin (r + 1)) :
    prefixProd (fun k => e (g k)) m = e (prefixProd g m) := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, ih, map_mul]

/-- **Nerve operators are natural** in an equivariant map of states together with a homomorphism
of labels. -/
theorem nerveOp_equivariant (A : RightActData S H) (A' : RightActData S' H') (f : S → S') (e : H →* H')
    (hf : ∀ x h, f (A.act x h) = A'.act (f x) (e h)) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (p : S × (Fin r → H)) :
    nerveOp A' α (f p.1, fun k => e (p.2 k)) =
      (f (nerveOp A α p).1, fun k => e ((nerveOp A α p).2 k)) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · change A'.act (f p.1) (prefixProd _ _) = f (A.act p.1 _)
    rw [prefixProd_map, hf]
  · change (prefixProd _ _)⁻¹ * prefixProd _ _ = e ((prefixProd _ _)⁻¹ * prefixProd _ _)
    rw [prefixProd_map, prefixProd_map, map_mul, map_inv]

end Transport

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Group G] (a : ContRightAction X G)

/-- **The partial products are the prefix products.** -/
theorem pprod_eq_prefixProd {n : ℕ} (g : Fin n → G) (i : Fin (n + 1)) :
    ContRightAction.pprod g i = prefixProd g i := by
  induction i using Fin.induction with
  | zero => rw [ContRightAction.pprod_zero, prefixProd_zero]
  | succ k ih => rw [ContRightAction.pprod_succ, prefixProd_succ, ih]

/-- The bare right action underlying `a`. The orientation of `act_mul` is reversed. -/
def underlyingRightAction : RightActData X G where
  act := a.act
  act_one := a.act_one
  act_mul x g h := (a.act_mul x g h).symm

theorem vertex_eq_act_prefixProd {n : ℕ} (x : X) (g : Fin n → G) (i : Fin (n + 1)) :
    a.vertex x g i = a.act x (prefixProd g i) := by
  rw [ContRightAction.vertex, pprod_eq_prefixProd]

/-- **Interval labels of strings**: `label (toLevel p) i j = P_i⁻¹ P_j`. -/
theorem label_toLevel {n : ℕ} (p : X × (Fin n → G)) (i j : Fin (n + 1)) (h : i ≤ j) :
    a.label (a.toLevel p) i j h = (prefixProd p.2 i)⁻¹ * prefixProd p.2 j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _)
    rw [a.label_self, inv_mul_cancel]
  | succ k ih =>
    rcases eq_or_lt_of_le h with hik | hik
    · subst hik
      rw [a.label_self, inv_mul_cancel]
    · have hk : i ≤ k.castSucc := Fin.le_castSucc_iff.2 hik
      rw [a.label_trans (a.toLevel p) i k.castSucc k.succ hk (Fin.castSucc_le_succ k),
        ih hk, a.label_toLevel_succ, prefixProd_succ, mul_assoc]

/-- **The prefix operator contract**: `θ^*` on levels is `nerveOp θ` in the coordinates `ofLevel`. -/
theorem prefixOperatorContract :
    ∀ {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (F : a.actionCat.Level n),
      a.ofLevel (a.actionCat.levelMap θ F) = nerveOp (underlyingRightAction a) θ (a.ofLevel F) := by
  intro m n θ F
  conv_lhs => rw [← a.toLevel_ofLevel F]
  rw [a.ofLevel_levelMap]
  refine Prod.ext ?_ (funext fun k => ?_)
  · exact vertex_eq_act_prefixProd a _ _ _
  · exact label_toLevel a _ _ _ _

end StableAdams.ConnectiveComplexKTheory.TopReal
