module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative extension of homotopies to a weak equivalence, uncurried

For a weak equivalence `λ : A → B` of Kan complexes and a monomorphism `i : L ↪ K`: given `a_L : L → A`,
a bottom map `b : K → B` and a homotopy `h_L : Δ[1] × L → B` from `b|_L` to `λ a_L`, there are
`a : K → A` extending `a_L` and `h : Δ[1] × K → B` extending `h_L`, from `b` to `λ a`.

This is the uncurried form of `MapPathT.extend_homotopy` (the mapping-path trivial fibration).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe u

open SSet FunComplex PW MapPathT StableAdams.GammaSpaceHomotopyTheory

/-- The vertex `e` of `Δ[1]`. -/
abbrev vI (e : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := (stdSimplex.obj₀Equiv (n := 1)).symm e

/-- **Relative extension of a homotopy to a weak equivalence** (uncurried). -/
theorem box_extend {A B : SSet.{u}} [KanComplex A] [KanComplex B] (l : A ⟶ B)
    (hl : SSetW.IsWeakEquivalence l) {L K : SSet.{u}} (i : L ⟶ K) [Mono i] (aL : L ⟶ A) (b : K ⟶ B)
    (hL : (Δ[1] : SSet.{u}) ⊗ L ⟶ B)
    (h0 : lift (SSet.const (vI 0)) (𝟙 L) ≫ hL = i ≫ b) (h1 : lift (SSet.const (vI 1)) (𝟙 L) ≫ hL = aL ≫ l) :
    ∃ (a : K ⟶ A) (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ B), i ≫ a = aL ∧ (Δ[1] ◁ i) ≫ H = hL ∧
      lift (SSet.const (vI 0)) (𝟙 K) ≫ H = b ∧ lift (SSet.const (vI 1)) (𝟙 K) ≫ H = a ≫ l := by
  obtain ⟨a, h, ha, hh, he0, he1⟩ := extend_homotopy l hl i aL b (curryM hL)
    (by rw [curry_eval]; exact h0) (by rw [curry_eval]; exact h1)
  refine ⟨a, uncurryM h, ha, ?_, ?_, ?_⟩
  · rw [← uncurry_comp, hh, uncurry_curry]
  · rw [← curry_eval, curry_uncurry, he0]
  · rw [← curry_eval, curry_uncurry, he1]

end CohEq

end StableAdams.SectionedFibrationClassification
