module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.UniqueFactorizationDomain.DenominatorAtPrimeElements

@[expose] public section

/-!
# Integrality over a UFD is local at prime elements

`isIntegral_of_forall_prime`: let `P` be a UFD with fraction field `K`, and `L/K` a field
extension. Suppose `b ∈ L` is algebraic over `K` and, for every prime `f` of `P`, `s b` is integral
over `P` for some `s ∉ (f)`. Then `b` is integral over `P`. The coefficients of `minpoly K b`,
scaled by powers of `s`, are those of `minpoly P (s b)`; `mem_range_of_forall_prime` applies.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {P K L : Type*} [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P] [Field K]
  [Algebra P K] [IsFractionRing P K] [Field L] [Algebra K L] [Algebra P L] [IsScalarTower P K L]

/-- **Integrality is local at prime elements.** -/
theorem isIntegral_of_forall_prime (b : L) (hb : IsIntegral K b)
    (h : ∀ f : P, Prime f → ∃ s : P, ¬ f ∣ s ∧ IsIntegral P (algebraMap P L s * b)) :
    IsIntegral P b := by
  classical
  set p := minpoly K b with hpdef
  have hcoeff : ∀ i, ∃ a : P, algebraMap P K a = p.coeff i := by
    intro i
    refine mem_range_of_forall_prime (p.coeff i) fun f hf => ?_
    obtain ⟨s, hfs, hs⟩ := h f hf
    have hs0 : s ≠ 0 := fun h0 => hfs (h0 ▸ dvd_zero f)
    have hsK : algebraMap P K s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective P K)).2 hs0
    have hsm : algebraMap P L s * b = algebraMap P K s • b := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    have h1 : minpoly K (algebraMap P K s • b) = p.scaleRoots (algebraMap P K s) :=
      IsIntegrallyClosed.minpoly_smul hsK hb
    have h2 : minpoly K (algebraMap P L s * b) =
        (minpoly P (algebraMap P L s * b)).map (algebraMap P K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' K hs
    conv_lhs at h2 => rw [hsm, h1]
    have h3 := congrArg (fun q : K[X] => q.coeff i) h2
    simp only [coeff_scaleRoots, coeff_map] at h3
    refine ⟨s ^ (p.natDegree - i), (minpoly P (algebraMap P L s * b)).coeff i,
      fun hd => hfs (hf.dvd_of_dvd_pow hd), ?_⟩
    rw [map_pow, ← h3, mul_comm]
  have hlifts : p ∈ Polynomial.lifts (algebraMap P K) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun i => by
      obtain ⟨a, ha⟩ := hcoeff i
      exact ⟨a, ha⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (minpoly.monic hb)
  refine ⟨q, hqm, ?_⟩
  have : Polynomial.aeval b (q.map (algebraMap P K)) = 0 := by rw [hq]; exact minpoly.aeval K b
  rwa [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def] at this

end AnalyticNormal

end StableAdams.EtaleHomotopyType
