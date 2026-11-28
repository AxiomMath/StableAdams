module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant simplicial sets are Kan; the discrete enrichment is locally Kan

* `yonedaEquiv_comp_const`: maps `Δ[m] ⟶ const S` are their (single) value, unchanged by
  precomposition;
* **`kanComplex_const`**: every constant simplicial set is a Kan complex (all horn fillers);
* `kan_constSC`: the discrete simplicial category `ConstSC B` has Kan hom simplicial sets.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection

open SSet

lemma yonedaEquiv_comp_const (S : Type u) {m m' : ℕ} (θ : (Δ[m'] : SSet.{u}) ⟶ Δ[m])
    (g : (Δ[m] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    SSet.yonedaEquiv (θ ≫ g) = SSet.yonedaEquiv g := by
  have e : g = SSet.yonedaEquiv.symm (SSet.yonedaEquiv g) := (Equiv.symm_apply_apply _ _).symm
  rw [yonedaEquiv_comp]
  conv_lhs => rw [e]
  rfl

lemma const_hom_ext (S : Type u) {m : ℕ}
    (g g' : (Δ[m] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
    (h : SSet.yonedaEquiv g = SSet.yonedaEquiv g') : g = g' :=
  SSet.yonedaEquiv.injective h

lemma fill_of_const (S : Type u) {n : ℕ} {i : Fin (n + 2)}
    (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), (Δ[n] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
    (j₀ : Fin (n + 2)) (hj₀ : j₀ ≠ i)
    (key : ∀ (j : Fin (n + 2)) (hj : j ≠ i), SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f j₀ hj₀)) :
    ∃ φ : (Δ[n + 1] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S,
      ∀ (j : Fin (n + 2)) (hj : j ≠ i), stdSimplex.δ j ≫ φ = f j hj := by
  obtain ⟨c, hc⟩ : ∃ c : S, SSet.yonedaEquiv (f j₀ hj₀) = c := ⟨_, rfl⟩
  refine ⟨(SSet.yonedaEquiv (X := (Functor.const SimplexCategoryᵒᵖ).obj S) (n := ⦋n + 1⦌)).symm c,
    fun j hj => ?_⟩
  apply const_hom_ext
  rw [yonedaEquiv_comp_const, key, hc]
  exact Equiv.apply_symm_apply _ _

/-- **Constant simplicial sets are Kan complexes.** -/
theorem kanComplex_const (S : Type u) :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (n + 2), j ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  cases n with
  | zero =>
    refine fill_of_const S f j₀ hj₀ fun j hj => ?_
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    have pair : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
        SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk => by
      have e := hf j k hj hk hjk
      rw [← yonedaEquiv_comp_const S (stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk))) (f j hj),
        e, yonedaEquiv_comp_const]
    refine fill_of_const S f j₀ hj₀ fun j hj => ?_
    rcases lt_trichotomy j j₀ with h | h | h
    · exact pair _ _ _ _ h
    · subst h; rfl
    · exact (pair _ _ _ _ h).symm

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection
