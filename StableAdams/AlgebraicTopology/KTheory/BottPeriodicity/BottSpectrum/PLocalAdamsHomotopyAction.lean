module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integers prime to `p` are units of `ℤ_(p)`

For a prime `p` and `q` coprime to `p`, `q` lies in the complement of the prime ideal `(p)` of `ℤ`
(`q_mem_primeCompl`), so it is a unit of the localization `ℤ_(p)` (`qUnit`, `qUnit_coe`).
-/

noncomputable section

open CategoryTheory Limits Matrix Set Topology
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

theorem q_mem_primeCompl (p q : ℕ) (hp : p.Prime) [(Ideal.span {(p : ℤ)}).IsPrime] (hqp : Nat.Coprime q p) :
    (q : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
  change (q : ℤ) ∉ Ideal.span {(p : ℤ)}
  rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 hqp.symm

/-- `q` as a unit of `ℤ_(p)`. -/
def qUnit (p q : ℕ) (hp : p.Prime) [(Ideal.span {(p : ℤ)}).IsPrime] (hqp : Nat.Coprime q p) :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ :=
  (show IsUnit ((q : ℕ) : Localization.AtPrime (Ideal.span {(p : ℤ)})) by
    have h := IsLocalization.map_units (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (⟨(q : ℤ), q_mem_primeCompl p q hp hqp⟩ : (Ideal.span {(p : ℤ)}).primeCompl)
    rwa [map_natCast] at h).unit

theorem qUnit_coe (p q : ℕ) (hp : p.Prime) [(Ideal.span {(p : ℤ)}).IsPrime] (hqp : Nat.Coprime q p) :
    ((qUnit p q hp hqp : (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ) :
      Localization.AtPrime (Ideal.span {(p : ℤ)})) = (q : Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  IsUnit.unit_spec _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
