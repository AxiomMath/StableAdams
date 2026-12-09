module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FillingFunctor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FiniteSupport

@[expose] public section

/-!
# Free Kan filling: the size bound

The size of a simplicial set is the cardinality of `Σ n, X_n`. For an infinite `κ` with `|X| ≤ κ`: a finite simplicial
set has at most `κ` maps into `X` (a map is determined by its values on the finitely many nondegenerate simplices),
so there are at most `κ` horn labels, each stage has size at most `κ`, and so does the countable union `T X`.
-/

open CategoryTheory Limits Simplicial Opposite Cardinal

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

/-- **The size of a simplicial set.** -/
def size (X : SSet.{u}) : Cardinal.{u} := #(Σ n : ℕ, X _⦋n⦌)

lemma mk_sigma_countable_le {ι : Type} [Countable ι] {A : ι → Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ i, #(A i) ≤ κ) : #(Σ i, A i) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have : lift.{u} #ι ≤ κ := (lift_le_aleph0.2 (mk_le_aleph0)).trans hκ
  exact mul_le_of_le hκ this (ciSup_le' h)

lemma mk_obj_le_size (X : SSet.{u}) (n : ℕ) : #(X _⦋n⦌) ≤ size X :=
  mk_le_of_injective (f := fun x => (⟨n, x⟩ : Σ n : ℕ, X _⦋n⦌)) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

lemma hom_eq_of_nonDegenerate {K Y : SSet.{u}} {a a' : K ⟶ Y}
    (h : ∀ x : (Σ p : ℕ, K.nonDegenerate p), a.app _ x.2.1 = a'.app _ x.2.1) : a = a' := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have hz : z ∈ (⨆ x : (Σ p : ℕ, K.nonDegenerate p), Subcomplex.ofSimplex x.2.1).obj U := by
    rw [Subcomplex.iSup_ofSimplex_nonDegenerate_eq_top K]
    trivial
  obtain ⟨x, hx⟩ := (mem_iSup_obj _ _).1 hz
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h x]

/-- **A finite simplicial set has at most `κ` maps into `Y`.** -/
lemma mk_hom_le {K Y : SSet.{u}} [K.Finite] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hY : size Y ≤ κ) :
    #(K ⟶ Y) ≤ κ := by
  have : Fintype (Σ p : ℕ, K.nonDegenerate p) := Fintype.ofFinite _
  refine (mk_le_of_injective (f := fun (a : K ⟶ Y) (x : Σ p : ℕ, K.nonDegenerate p) =>
    (⟨x.1, a.app _ x.2.1⟩ : Σ n : ℕ, Y _⦋n⦌)) fun a a' h =>
      hom_eq_of_nonDegenerate fun x => eq_of_heq (Sigma.mk.inj (congrFun h x)).2).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_fintype (Σ p : ℕ, K.nonDegenerate p)]
  exact (power_le_power_right hY).trans (power_nat_le hκ)

lemma mk_lab_le {Y : SSet.{u}} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hY : size Y ≤ κ) : #(Lab Y) ≤ κ := by
  refine (mk_le_of_injective (f := fun l : Lab Y =>
    (⟨l.n, l.i, l.a⟩ : Σ n : ℕ, Σ i : Fin (n + 2), ((Λ[n + 1, i] : SSet.{u}) ⟶ Y))) ?_).trans ?_
  · rintro ⟨n, i, a⟩ ⟨n', i', a'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq] at h
    subst h
    rfl
  · exact mk_sigma_countable_le hκ fun n => mk_sigma_countable_le hκ fun i => mk_hom_le hκ hY

/-- **One stage has size at most `κ`.** -/
lemma size_St_le {Y : SSet.{u}} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hY : size Y ≤ κ) : size (St Y) ≤ κ := by
  refine mk_sigma_countable_le hκ fun n => ?_
  change #(Y _⦋n⦌ ⊕ NewS Y (op ⦋n⦌)) ≤ κ
  rw [mk_sum, lift_id, lift_id]
  refine add_le_of_le hκ ((mk_obj_le_size Y n).trans hY) ?_
  refine (mk_le_of_injective (f := fun x : NewS Y (op ⦋n⦌) =>
    (⟨x.1, x.2.1⟩ : Σ l : Lab Y, (Δ[l.n + 1] : SSet.{u}) _⦋n⦌)) ?_).trans ?_
  · rintro ⟨l, t, ht⟩ ⟨l', t', ht'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq] at h
    subst h
    rfl
  · rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hκ (mk_lab_le hκ hY) (ciSup_le' fun l => ?_))
    exact (mk_le_aleph0 (α := (Δ[l.n + 1] : SSet.{u}) _⦋n⦌)).trans hκ

/-- **`T X` has size at most `κ`** if `X` does, for infinite `κ`. -/
theorem size_T_le {X : SSet.{u}} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : size X ≤ κ) : size (T.obj X) ≤ κ := by
  have hr : ∀ r, size ((towerF r).obj X) ≤ κ := by
    intro r
    induction r
    case zero => exact hX
    case succ r ih => exact size_St_le hκ ih
  refine (mk_le_of_surjective (f := fun x : Σ r : ℕ, Σ n : ℕ, ((towerF r).obj X) _⦋n⦌ =>
    (⟨x.2.1, (ιr X x.1).app _ x.2.2⟩ : Σ n : ℕ, (T.obj X) _⦋n⦌)) ?_).trans
    (mk_sigma_countable_le hκ fun r => hr r)
  rintro ⟨n, x⟩
  obtain ⟨r, x', rfl⟩ := exists_rep x
  exact ⟨⟨r, n, x'⟩, rfl⟩

end KanFill

end StableAdams.SectionedFibrationClassification
