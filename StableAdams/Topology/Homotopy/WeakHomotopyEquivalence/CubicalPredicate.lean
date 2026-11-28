module

public import StableAdams.Topology.Homotopy.SerreFibration.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two ordinary weak-equivalence predicates agree

`StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence` (bijective on `π₀` and on every `π_{n+1}`) and
`StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence` (surjective and injective on path components and
bijective on every cubical `π_n`, `n ≥ 0`) are the same predicate
(`isWeakHomotopyEquivalence_iff_isCubical`), and the two cube-tested Serre predicates
`StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre` and `StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration` agree (`isSerre_iff`).
-/

open scoped unitInterval Topology Topology.Homotopy

universe u v w

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem homotopyGroupMap_eq_sffc (N : Type*) (f : C(X, Y)) (x : X) :
    homotopyGroupMap N f x = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f (rfl : f x = f x) := by
  funext c
  induction c using Quotient.inductionOn with
  | h γ => rfl

theorem zerothMap_bijective_iff (f : C(X, Y)) :
    Function.Bijective (zerothMap f) ↔
      (∀ y, ∃ x, Joined (f x) y) ∧ (∀ x x', Joined (f x) (f x') → Joined x x') := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun y => ?_, fun x x' h => ?_⟩
    · obtain ⟨a, ha⟩ := hs (ZerothHomotopy.mk y)
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      exact ⟨x, Quotient.exact ha⟩
    · exact Quotient.exact (hi (a₁ := .mk x) (a₂ := .mk x') (Quotient.sound h))
  · rintro ⟨h1, h2⟩
    refine ⟨fun a a' h => ?_, fun b => ?_⟩
    · induction a using Quotient.inductionOn with | h x => ?_
      induction a' using Quotient.inductionOn with | h x' => ?_
      exact Quotient.sound (h2 x x' (Quotient.exact h))
    · induction b using Quotient.inductionOn with | h y => ?_
      obtain ⟨x, hx⟩ := h1 y
      exact ⟨.mk x, Quotient.sound hx⟩

/-- **The two ordinary weak-equivalence predicates agree.** -/
theorem isWeakHomotopyEquivalence_iff_isCubical (f : C(X, Y)) :
    IsWeakHomotopyEquivalence f ↔ StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence f := by
  rw [IsWeakHomotopyEquivalence, zerothMap_bijective_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun n x => ?_⟩
    rcases n with _ | n
    · exact StableAdams.ArithmeticFractureSquare.Serre.bijective_map_zero_of h1 h2 x
    · rw [← homotopyGroupMap_eq_sffc]; exact h3 n x
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun n x => by rw [homotopyGroupMap_eq_sffc]; exact h3 (n + 1) x⟩

/-- The two cube-tested Serre predicates agree. -/
theorem isSerre_iff {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (q : C(E, B)) :
    StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre q ↔ StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration q :=
  ⟨fun h m g H h0 => h m g H (Set.subset_univ _) h0, fun h m g H _ h0 => h m g H h0⟩

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
