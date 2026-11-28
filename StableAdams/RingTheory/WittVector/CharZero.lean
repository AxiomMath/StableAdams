module

public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Algebra.CharP.ZeroOrPrime
import StableAdams.RingTheory.WittVector.Domain
import StableAdams.RingTheory.WittVector.ResidueMap

@[expose] public section

namespace StableAdams

theorem witt_charZero (q : ℕ) [Fact q.Prime] (R : Type*) [CommRing R] [IsDomain R]
    [CharP R q] : CharZero (WittVector q R) := by
  letI : IsDomain (WittVector q R) := witt_integral_domain q R
  obtain ⟨⟨ρ, hρ, hcoeff0⟩, hcoeff1, hqne⟩ := witt_residue_and_prime_nonzero q R
  have hD := domain_characteristic_dichotomy (WittVector q R)
  rcases hD.1 with h | ⟨r, hr, hc⟩
  · exact h
  · exfalso
    letI : Fact r.Prime := hr
    letI : CharP (WittVector q R) r := hc
    have h0 : ((r : ℕ) : WittVector q R) = 0 := CharP.cast_eq_zero (WittVector q R) r
    have hR : ((r : ℕ) : R) = 0 := by
      have := congrArg ρ h0
      rw [hρ] at this
      rwa [map_natCast, map_zero] at this
    have hdiv : q ∣ r := ((domain_characteristic_dichotomy R).2 q r).mp hR
    have heq : q = r :=
      ((Nat.dvd_prime hr.out).mp hdiv).resolve_left (Fact.out : q.Prime).ne_one
    subst heq
    exact hqne h0

end StableAdams
