module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polynomial-root closure and sums of prime ideals

`HasRootsOfDegree n R`: every monic polynomial of degree `n` over `R` has a root (Datta 6.10,
`n`-adically closed); `QuadClosed R := HasRootsOfDegree 2 R` (Datta 6.1).  Stable under surjective
ring maps (Datta 6.2) and localization (Datta 6.4).

`QuadClosed.sup_isPrime` (Datta 6.9, after Hochster–Huneke): in a quadratically closed ring two
primes `p₁, p₂` (not necessarily distinct) have `p₁ + p₂ = ⊤` or `p₁ + p₂` prime.

Source: R. Datta, arXiv:1209.2220v4, §6.
-/

namespace StableAdams.HenselianJoin

open Polynomial

universe u v

/-- Every monic polynomial of degree `n` has a root. -/
def HasRootsOfDegree (n : ℕ) (R : Type u) [CommRing R] : Prop :=
  ∀ f : R[X], f.Monic → f.natDegree = n → ∃ x, f.IsRoot x

/-- Quadratically closed: every monic quadratic has a root. -/
abbrev QuadClosed (R : Type u) [CommRing R] : Prop := HasRootsOfDegree 2 R

variable {R : Type u} [CommRing R]

theorem QuadClosed.exists_root (h : QuadClosed R) (b c : R) : ∃ x : R, x ^ 2 + b * x + c = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := h (C 1 * X ^ 2 + C b * X + C c) (leadingCoeff_quadratic one_ne_zero)
    (natDegree_quadratic one_ne_zero)
  exact ⟨x, by simpa [IsRoot] using hx⟩

/-- **Datta 6.9** (Hochster–Huneke): in a quadratically closed ring, the sum of two prime ideals
is either the unit ideal or prime. -/
theorem QuadClosed.sup_isPrime (h : QuadClosed R) {p₁ p₂ : Ideal R} [hp₁ : p₁.IsPrime]
    [hp₂ : p₂.IsPrime] (hne : p₁ ⊔ p₂ ≠ ⊤) : (p₁ ⊔ p₂).IsPrime := by
  refine ⟨hne, fun {x y} hxy => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hxy
  obtain ⟨u, hu⟩ := h.exists_root (y - x) (-a)
  have hua : u * (u + (y - x)) ∈ p₁ := by
    have : u * (u + (y - x)) = a := by linear_combination hu
    rw [this]; exact ha
  have hub : (x - u) * (x + u + (y - x)) ∈ p₂ := by
    have : (x - u) * (x + u + (y - x)) = b := by linear_combination -hu - hab
    rw [this]; exact hb
  have m1 : ∀ {w}, w ∈ p₁ → w ∈ p₁ ⊔ p₂ := fun hw => Ideal.mem_sup_left hw
  have m2 : ∀ {w}, w ∈ p₂ → w ∈ p₁ ⊔ p₂ := fun hw => Ideal.mem_sup_right hw
  rcases hp₁.mem_or_mem hua with h1 | h1 <;> rcases hp₂.mem_or_mem hub with h2 | h2
  · left
    have : x = (x - u) + u := by ring
    rw [this]; exact Ideal.add_mem _ (m2 h2) (m1 h1)
  · right
    have : y = (x + u + (y - x)) - u := by ring
    rw [this]; exact Ideal.sub_mem _ (m2 h2) (m1 h1)
  · right
    have : y = (x - u) + (u + (y - x)) := by ring
    rw [this]; exact Ideal.add_mem _ (m2 h2) (m1 h1)
  · left
    have : x = (x + u + (y - x)) - (u + (y - x)) := by ring
    rw [this]; exact Ideal.sub_mem _ (m2 h2) (m1 h1)

end StableAdams.HenselianJoin
