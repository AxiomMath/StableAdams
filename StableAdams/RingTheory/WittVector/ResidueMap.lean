module

public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace StableAdams

theorem witt_residue_and_prime_nonzero (q : ℕ) [Fact q.Prime] (R : Type*)
    [CommRing R] [Nontrivial R] [CharP R q] :
    (∃ ρ : WittVector q R →+* R,
      ρ = WittVector.constantCoeff (p := q) (R := R) ∧
      ∀ w : WittVector q R, ρ w = w.coeff 0) ∧
    (q : WittVector q R).coeff 1 = 1 ∧ (q : WittVector q R) ≠ 0 :=
  ⟨⟨WittVector.constantCoeff, rfl, fun _ => rfl⟩, WittVector.coeff_p_one q R,
    WittVector.p_nonzero q R⟩

end StableAdams
