module

public import Mathlib.RingTheory.WittVector.Teichmuller

@[expose] public section

namespace StableAdams.WittFrobeniusTeichmuller

theorem teichmuller_multiplicative_lift.{u, v}
    (q : ℕ) [Fact q.Prime] (R : Type u) (S : Type v) [CommRing R] [CommRing S] :
    ∃ t : R →* WittVector q R,
      t = WittVector.teichmuller q ∧
      (∀ a : R, (t a).coeff 0 = a) ∧
      (∀ (a : R) (n : ℕ), 0 < n → (t a).coeff n = 0) ∧
      t 1 = 1 ∧
      (∀ a b : R, t (a * b) = t a * t b) ∧
      (∀ (a : R) (n : ℕ), t (a ^ n) = t a ^ n) ∧
      (∀ (f : R →+* S) (a : R), WittVector.map f (t a) = WittVector.teichmuller q (f a)) :=
  ⟨WittVector.teichmuller q, rfl, WittVector.teichmuller_coeff_zero q,
    WittVector.teichmuller_coeff_pos q, map_one _, map_mul _, map_pow _,
    fun f a => WittVector.map_teichmuller q f a⟩

end StableAdams.WittFrobeniusTeichmuller
