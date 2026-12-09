module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Circle
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.Hom
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity-labelled operators of the Barratt–Eccles operator category

For a based map `α : 𝐦 → 𝐧` we write `idLab q α : DHom q 𝐦 𝐧` for the operator of `𝒟` carrying
the *identity* operation of `E(|α⁻¹(j)|)` (the identity permutation in every coordinate) at
every nonbase output `j`. These form a subcategory along maps that are monotone on their
support (`SuppMono`):

* `fibL_comp_of_suppMono`: for `α` monotone on its support, the composite fiber in reference
  order is the concatenation of the inner fibers in the reference order of the outer fiber;
* `idLab_comp`: hence `idLab α ∘ idLab β = idLab (α ≫ β)` in `𝒟`;
* the maps of the simplicial circle are monotone on their support (`suppMono_circle`);
  `circLab θ = idLab (circle.map θ)` is the identity-labelled operator of a simplicial operator `θ`
  of the circle.

The identity operations are *not* a symmetric suboperad: nothing here makes any multiplication
commutative.
-/

open CategoryTheory Opposite Simplicial Equiv

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp FinPt

variable {X Y Z : FinPt}

/-- A based map is monotone on its support. -/
def SuppMono (α : X ⟶ Y) : Prop :=
  ∀ x x' : X.Elt, α.toFun x ≠ 0 → α.toFun x' ≠ 0 → x ≤ x' → α.toFun x ≤ α.toFun x'

lemma pairwise_fibL (α : X ⟶ Y) (j : Fin Y.n) : (fibL α j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

lemma pairwise_blk_one (α : X ⟶ Y) (i : Y.Elt) : (blk α (fun _ => 1) i).Pairwise (· < ·) := by
  unfold blk
  split_ifs with h
  · exact List.Pairwise.nil
  · rw [opList_one]; exact pairwise_fibL _ _

/-- **Ordered composition**: for `α` monotone on its support, the reference order of a composite
fiber is the concatenation, in the reference order of the outer fiber, of the inner fibers. -/
theorem fibL_comp_of_suppMono (α : X ⟶ Y) (β : Y ⟶ Z) (hα : SuppMono α) (k : Fin Z.n) :
    (fibL β k).flatMap (blk α fun _ => 1) = fibL (α ≫ β) k := by
  have hp : ((fibL β k).flatMap (blk α fun _ => 1)).Perm (fibL (α ≫ β) k) := by
    have := compList_perm α β (fun _ => 1) k 1
    unfold compList at this
    rwa [opList_one] at this
  refine hp.eq_of_pairwise' ?_ (pairwise_fibL _ _)
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => pairwise_blk_one α i, ?_⟩
  refine (pairwise_fibL β k).imp_of_mem fun {i i'} _ _ hii x hx y hy => ?_
  obtain ⟨hi0, hxi⟩ := mem_blk.1 hx
  obtain ⟨hi0', hyi⟩ := mem_blk.1 hy
  by_contra hxy
  push Not at hxy
  have := hα y x (by rw [hyi]; exact hi0') (by rw [hxi]; exact hi0) hxy
  rw [hxi, hyi] at this
  exact absurd hii (not_lt.2 this)

/-- The operator with the identity operation at every nonbase output. -/
def idLab (q : ℕ) (α : X ⟶ Y) : DHom q X Y := ⟨α, fun _ _ => 1⟩

@[simp] lemma idLab_α (q : ℕ) (α : X ⟶ Y) : (idLab q α).α = α := rfl

lemma idLab_map {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (α : X ⟶ Y) : (idLab q α).map θ = idLab q' α := rfl

/-- **Identity-labelled operators compose** along maps monotone on their support. -/
theorem idLab_comp (q : ℕ) (α : X ⟶ Y) (β : Y ⟶ Z) (hα : SuppMono α) :
    (idLab q α).comp (idLab q β) = idLab q (α ≫ β) := by
  refine DHom.ext_opList rfl fun k t => ?_
  rw [opList_comp]
  change (opList β k 1).flatMap (blk α fun _ => 1) = opList (α ≫ β) k 1
  rw [opList_one, opList_one]
  exact fibL_comp_of_suppMono α β hα k

lemma idLab_id (q : ℕ) (X : FinPt) : idLab q (𝟙 X) = DHom.id q X := rfl

/-! ### The circle -/

lemma cnt_mono {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) {j j' : Fin (k + 1)} (h : j ≤ j') :
    Circle.cnt θ j ≤ Circle.cnt θ j' := by
  unfold Circle.cnt
  exact Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact lt_of_lt_of_le ht h

/-- **The maps of the simplicial circle are monotone on their support.** -/
theorem suppMono_circle {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : SuppMono (circle.map θ) := by
  intro x x' hx hx' hxx'
  change Circle.act θ.unop.toOrderHom x ≤ Circle.act θ.unop.toOrderHom x'
  change Circle.act θ.unop.toOrderHom x ≠ 0 at hx
  change Circle.act θ.unop.toOrderHom x' ≠ 0 at hx'
  unfold Circle.act at hx hx' ⊢
  split_ifs at hx hx' ⊢ with h1 h2
  · exact Fin.mk_le_mk.2 (cnt_mono _ hxx')
  · exact absurd rfl hx'
  · exact absurd rfl hx
  · exact absurd rfl hx

/-- The identity-labelled operator of a simplicial operator of the circle. -/
abbrev circLab (q : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    DHom q (circle.obj K) (circle.obj L) :=
  idLab q (circle.map θ)

end StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification
