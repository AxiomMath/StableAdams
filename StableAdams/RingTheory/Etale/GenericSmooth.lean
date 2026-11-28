module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Localizations of reduced rings at minimal primes

`isField_loc_minimal`: the localization of a reduced ring at a minimal prime is a field.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open IsLocalRing

theorem isField_loc_minimal {A : Type*} [CommRing A] [IsReduced A]
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    haveI := hp.1.1
    IsField (Localization.AtPrime p) := by
  haveI := hp.1.1
  set L := Localization.AtPrime p
  haveI : IsReduced L := inferInstanceAs (IsReduced (Localization p.primeCompl))
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro x hx
  -- every prime of `L` is the maximal ideal, so `x` is nilpotent
  have hnil : x ∈ nilradical L := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    haveI : Q.IsPrime := hQ.1.1
    have hle : Q.comap (algebraMap A L) ≤ p :=
      (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))).trans
        (le_of_eq (IsLocalization.AtPrime.under_maximalIdeal L p))
    have heq : Q.comap (algebraMap A L) = p :=
      le_antisymm hle (hp.2 ⟨Ideal.comap_isPrime _ _, bot_le⟩ hle)
    have : Q = maximalIdeal L := by
      rw [← IsLocalization.map_under p.primeCompl L Q]
      change Ideal.map _ (Q.comap (algebraMap A L)) = _
      rw [heq, Localization.AtPrime.map_eq_maximalIdeal]
    rw [this]; exact hx
  exact (IsNilpotent.eq_zero hnil) ▸ Ideal.zero_mem _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
