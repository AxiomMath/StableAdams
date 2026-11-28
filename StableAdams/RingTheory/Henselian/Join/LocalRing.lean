module

public import StableAdams.RingTheory.Henselian.Join.IrreducibleIntersection
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joins of subrings of a field

* `isLocalRing_of_isIntegral`: if `B` is local, integral over `A` and `A → B` is injective, then `A`
  is local.
* `locSub R U`: the localization of a subring `R` of a field `Ω` at a submonoid `U ∌ 0`, as a subring
  of `Ω` (`{x | ∃ a ∈ R, s ∈ U, x s = a}`), with `IsLocalization U (locSub R U)`.
* `join_isLocalRing`: let `R ⊆ Ω` have the irreducible intersection property, `P i` primes of `R`
  (`ι` nonempty), and `H i ⊆ Ω` subrings with `H i ⊆ R_{P i}` and `R_{P i}` integral over `H i`.
  Then the join `⨆ i, H i` is a local ring.  This is the locality half of Artin's join theorem
  (Hübner–Schmidt 6.1) in the form used there: `R = Ā` is the integral closure of `A` in an
  algebraically closed field, `H i` are the embedded henselizations.
-/

namespace StableAdams.HenselianJoin

universe u v

open Polynomial

/-- **Integral extensions of local rings descend locality.** -/
theorem isLocalRing_of_isIntegral {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [IsLocalRing B] (hinj : Function.Injective (algebraMap A B)) :
    IsLocalRing A := by
  have : Nontrivial A := nontrivial_of_ne 0 1 fun h => zero_ne_one (α := B) (by
    rw [← map_zero (algebraMap A B), h, map_one])
  refine IsLocalRing.of_unique_max_ideal ?_
  have key : ∀ m : Ideal A, m.IsMaximal → m = (IsLocalRing.maximalIdeal B).comap (algebraMap A B) := by
    intro m hm
    obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) m (by
      intro x hx
      rw [RingHom.mem_ker, ← map_zero (algebraMap A B)] at hx
      rw [hinj hx]; exact m.zero_mem)
    rw [← hQm, IsLocalRing.eq_maximalIdeal hQ]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  exact ⟨m, hm, fun n hn => (key n hn).trans (key m hm).symm⟩

variable {Ω : Type u} [Field Ω]

/-- The localization of a subring of a field at a submonoid, inside the field. -/
def locSub (R : Subring Ω) (U : Submonoid R) : Subring Ω where
  carrier := {x | ∃ a : R, ∃ s ∈ U, x * (s : Ω) = a}
  one_mem' := ⟨1, 1, U.one_mem, by simp⟩
  zero_mem' := ⟨0, 1, U.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    exact ⟨a * b, s * t, U.mul_mem hs ht, by
      simp only [Subring.coe_mul]; rw [← ha, ← hb]; ring⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    exact ⟨a * t + b * s, s * t, U.mul_mem hs ht, by
      simp only [Subring.coe_mul, Subring.coe_add]; rw [← ha, ← hb]; ring⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, ha⟩
    exact ⟨-a, s, hs, by simp only [Subring.coe_neg]; rw [← ha]; ring⟩

variable (R : Subring Ω)

theorem le_locSub (U : Submonoid R) : R ≤ locSub R U := fun x hx => ⟨⟨x, hx⟩, 1, U.one_mem, by simp⟩

theorem inv_mem_locSub {U : Submonoid R} {s : R} (hs : s ∈ U) : (s : Ω)⁻¹ ∈ locSub R U := by
  by_cases h0 : (s : Ω) = 0
  · rw [h0, inv_zero]; exact (locSub R U).zero_mem
  · exact ⟨1, s, hs, by rw [inv_mul_cancel₀ h0]; rfl⟩

theorem mem_locSub_iff {U : Submonoid R} (h0 : ∀ s ∈ U, (s : Ω) ≠ 0) (x : Ω) :
    x ∈ locSub R U ↔ ∃ a : R, ∃ s ∈ U, x = a * (s : Ω)⁻¹ := by
  constructor
  · rintro ⟨a, s, hs, ha⟩
    exact ⟨a, s, hs, by rw [← ha, mul_assoc, mul_inv_cancel₀ (h0 s hs), mul_one]⟩
  · rintro ⟨a, s, hs, rfl⟩
    exact (locSub R U).mul_mem (le_locSub R U a.2) (inv_mem_locSub R hs)

/-- The inclusion `R → locSub R U`. -/
def locSubMap (U : Submonoid R) : R →+* locSub R U := Subring.inclusion (le_locSub R U)

instance (U : Submonoid R) : Algebra R (locSub R U) := (locSubMap R U).toAlgebra

theorem isLocalization_locSub (U : Submonoid R) (h0 : ∀ s ∈ U, (s : Ω) ≠ 0) :
    IsLocalization U (locSub R U) where
  map_units s := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(s.1 : Ω)⁻¹, inv_mem_locSub R s.2⟩, Subtype.ext ?_⟩
    change (s.1 : Ω) * (s.1 : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ (h0 s.1 s.2)
  surj x := by
    obtain ⟨a, s, hs, ha⟩ := x.2
    exact ⟨⟨a, ⟨s, hs⟩⟩, Subtype.ext ha⟩
  exists_of_eq {a b} h := ⟨1, by
    have : (a : Ω) = b := congrArg (fun z : locSub R U => (z : Ω)) h
    rw [Subtype.ext this]⟩

/-- The localization of `R` at a prime, inside `Ω`. -/
abbrev locAt (P : Ideal R) [P.IsPrime] : Subring Ω := locSub R P.primeCompl

theorem locAt_le_locSub {ι : Type v} (P : ι → Ideal R) [∀ i, (P i).IsPrime] (i : ι) :
    locAt R (P i) ≤ locSub R (complSup P) := by
  rintro x ⟨a, s, hs, ha⟩
  exact ⟨a, s, Submonoid.mem_iSup_of_mem (S := fun i => (P i).primeCompl) i hs, ha⟩

theorem complSup_ne_zero {ι : Type v} (P : ι → Ideal R) [∀ i, (P i).IsPrime] :
    ∀ s ∈ complSup P, (s : Ω) ≠ 0 := by
  intro s hs
  refine Submonoid.iSup_induction (fun i => (P i).primeCompl) (motive := fun s : R => (s : Ω) ≠ 0) hs
    ?_ ?_ ?_
  · intro i x hx h0
    exact hx (by rw [show x = 0 from Subtype.ext h0]; exact (P i).zero_mem)
  · exact one_ne_zero
  · intro x y hx hy; rw [Subring.coe_mul]; exact mul_ne_zero hx hy

theorem isIntegral_mono {H D : Subring Ω} (h : H ≤ D) {x : Ω} (hx : IsIntegral H x) :
    IsIntegral D x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subring.inclusion h), hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpx

/-- Integrality over a subring `D ⊆ Ω` of a subring `L ⊇ D`, transferred to `L` as a `D`-algebra. -/
theorem algebraIsIntegral_of_forall {D L : Subring Ω} (h : D ≤ L)
    (hint : ∀ x ∈ L, IsIntegral D x) :
    @Algebra.IsIntegral D L _ _ (Subring.inclusion h).toAlgebra := by
  let : Algebra D L := (Subring.inclusion h).toAlgebra
  refine ⟨fun y => ?_⟩
  let f : L →ₐ[D] Ω := { L.subtype with commutes' := fun _ => rfl }
  exact (isIntegral_algHom_iff f Subtype.val_injective).1 (hint y y.2)

/-- **Locality of joins.** -/
theorem join_isLocalRing (hR : IrredInter R) {ι : Type v} [Nonempty ι] (P : ι → Ideal R)
    [∀ i, (P i).IsPrime] (H : ι → Subring Ω) (hle : ∀ i, H i ≤ locAt R (P i))
    (hint : ∀ i, ∀ x ∈ locAt R (P i), IsIntegral (H i) x) : IsLocalRing ↥(⨆ i, H i) := by
  set D := ⨆ i, H i
  set L := locSub R (complSup P)
  have hDL : D ≤ L := iSup_le fun i => (hle i).trans (locAt_le_locSub R P i)
  have : IsLocalization (complSup P) L := isLocalization_locSub R _ (complSup_ne_zero R P)
  have : Nontrivial L := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hLloc : IsLocalRing L := hR.isLocalRing_localization P L
  have hiD : ∀ i, ∀ x ∈ locAt R (P i), IsIntegral D x := fun i x hx =>
    isIntegral_mono (le_iSup H i) (hint i x hx)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hR' : ∀ a : R, IsIntegral D (a : Ω) := fun a => hiD i₀ _ (le_locSub R _ a.2)
  have hinv : ∀ s ∈ complSup P, IsIntegral D ((s : Ω)⁻¹) := by
    intro s hs
    refine Submonoid.iSup_induction (fun i => (P i).primeCompl)
      (motive := fun s : R => IsIntegral D ((s : Ω)⁻¹)) hs ?_ ?_ ?_
    · intro i x hx; exact hiD i _ (inv_mem_locSub R hx)
    · simpa using isIntegral_one
    · intro x y hx hy; rw [Subring.coe_mul, mul_inv]; exact hx.mul hy
  have hLint : ∀ x ∈ L, IsIntegral D x := by
    intro x hx
    obtain ⟨a, s, hs, rfl⟩ := (mem_locSub_iff R (complSup_ne_zero R P) x).1 hx
    exact (hR' a).mul (hinv s hs)
  let : Algebra D L := (Subring.inclusion hDL).toAlgebra
  have := algebraIsIntegral_of_forall hDL hLint
  exact isLocalRing_of_isIntegral (A := D) (B := L) (Subring.inclusion_injective hDL)

end StableAdams.HenselianJoin
