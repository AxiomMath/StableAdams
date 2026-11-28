module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FiniteSupport
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.SizeBound
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Size of subcomplexes: unions and finite supports
-/

open CategoryTheory Limits Simplicial Opposite Cardinal

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

variable {X : SSet.{u}}

lemma size_subcomplex_eq (A : X.Subcomplex) : size (A : SSet.{u}) = #(Σ n : ℕ, A.obj (op ⦋n⦌)) := rfl

/-- The size of a union of at most `κ` subcomplexes of size at most `κ`. -/
lemma size_iSup_le {ι : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (W : ι → X.Subcomplex) (hι : #ι ≤ κ)
    (hW : ∀ i, size (W i : SSet.{u}) ≤ κ) : size ((⨆ i, W i : X.Subcomplex) : SSet.{u}) ≤ κ := by
  refine mk_sigma_countable_le hκ fun n => ?_
  change #((⨆ i, W i).obj (op ⦋n⦌)) ≤ κ
  rw [Subfunctor.iSup_obj]
  refine (mk_iUnion_le _).trans (mul_le_of_le hκ hι (ciSup_le' fun i => ?_))
  exact (mk_obj_le_size (W i : SSet.{u}) n).trans (hW i)

lemma size_sup_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {W W' : X.Subcomplex} (hW : size (W : SSet.{u}) ≤ κ)
    (hW' : size (W' : SSet.{u}) ≤ κ) : size ((W ⊔ W' : X.Subcomplex) : SSet.{u}) ≤ κ := by
  refine mk_sigma_countable_le hκ fun n => ?_
  change #((W ⊔ W').obj (op ⦋n⦌)) ≤ κ
  rw [Subfunctor.max_obj]
  exact (mk_union_le _ _).trans (add_le_of_le hκ ((mk_obj_le_size (W : SSet.{u}) n).trans hW)
    ((mk_obj_le_size (W' : SSet.{u}) n).trans hW'))

lemma size_range_le' {Y : SSet.{u}} (f : Y ⟶ X) : size (Subcomplex.range f : SSet.{u}) ≤ size Y :=
  mk_le_of_surjective (f := fun x : Σ n : ℕ, Y _⦋n⦌ => (⟨x.1, ⟨f.app _ x.2, ⟨x.2, rfl⟩⟩⟩ :
    Σ n : ℕ, (Subcomplex.range f).obj (op ⦋n⦌))) (by
      rintro ⟨n, _, ⟨y, rfl⟩⟩
      exact ⟨⟨n, y⟩, rfl⟩)

lemma size_ofSimplex_le {n : ℕ} (x : X _⦋n⦌) : size (Subcomplex.ofSimplex x : SSet.{u}) ≤ ℵ₀ := by
  have e : Subcomplex.ofSimplex x = Subcomplex.range (yonedaEquiv.symm x) := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  rw [e]
  exact (size_range_le' _).trans (mk_sigma_countable_le le_rfl fun m => mk_le_aleph0)

/-- **A finite support is countable.** -/
lemma size_genSub_le (S : Finset (Σ n : ℕ, X _⦋n⦌)) : size (genSub S : SSet.{u}) ≤ ℵ₀ :=
  size_iSup_le le_rfl _ (mk_le_aleph0) fun s => size_ofSimplex_le _

lemma size_range_le {Y : SSet.{u}} (f : Y ⟶ X) : size (Subcomplex.range f : SSet.{u}) ≤ size Y :=
  size_range_le' f

end KanFill

end StableAdams.SectionedFibrationClassification
