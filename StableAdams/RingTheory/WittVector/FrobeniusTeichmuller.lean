module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Frobenius
import StableAdams.RingTheory.WittVector.Teichmuller
import StableAdams.RingTheory.WittVector.FrobeniusMap

@[expose] public section

namespace StableAdams.WittFrobeniusTeichmuller

theorem witt_frobenius_teichmuller.{u}
    (q : ℕ) [Fact q.Prime] (R : Type u) [CommRing R] [CharP R q] (a : R) :
    WittVector.frobenius (WittVector.teichmuller q a) = (WittVector.teichmuller q a) ^ q := by
  obtain ⟨t, ht, -, -, -, -, hpow, hnat⟩ := teichmuller_multiplicative_lift q R R
  subst ht
  rw [witt_frobenius_coefficient_naturality q R, hnat (_root_.frobenius R q) a,
    frobenius_def, ← hpow]

end StableAdams.WittFrobeniusTeichmuller
