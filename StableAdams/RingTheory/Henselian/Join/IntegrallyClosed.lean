module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.RingTheory.Etale.IndEtale.NormalImage
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normality of joins of ind-étale subrings

* `isIntegrallyClosed_of_locally`: a subring `D` of a field in which every finite subset lies in an
  integrally closed subring `T ⊆ D` is integrally closed.
-/

namespace StableAdams.HenselianJoin

open Polynomial
open scoped TensorProduct

universe u

variable {Ω : Type u} [Field Ω]

theorem isIntegrallyClosed_of_locally (D : Subring Ω)
    (h : ∀ s : Finset Ω, (s : Set Ω) ⊆ D → ∃ T : Subring Ω, (s : Set Ω) ⊆ T ∧ T ≤ D ∧
      IsIntegrallyClosed T) : IsIntegrallyClosed D := by
  classical
  rw [isIntegrallyClosed_iff (FractionRing D)]
  intro w hw
  have hinj : Function.Injective (Algebra.ofId D Ω) := Subtype.val_injective
  let L : FractionRing D →ₐ[D] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId D Ω) hinj
  obtain ⟨n, d, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors D) w
  obtain ⟨p, hpm, hpw⟩ := hw
  -- a finite set containing `n`, `d` and the coefficients of `p`
  let s : Finset Ω := insert (n : Ω) (insert ((d : D) : Ω) (p.support.image fun i => (p.coeff i : Ω)))
  have hs : (s : Set Ω) ⊆ D := by
    intro x hx
    simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hx
    rcases hx with rfl | rfl | ⟨i, -, rfl⟩
    · exact n.2
    · exact (d : D).2
    · exact (p.coeff i).2
  obtain ⟨T, hsT, hTD, hT⟩ := h s hs
  have hnT : (n : Ω) ∈ T := hsT (Finset.mem_insert_self _ _)
  have hdT : ((d : D) : Ω) ∈ T := hsT (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcT : ∀ i, (p.coeff i : Ω) ∈ T := fun i => by
    by_cases hi : i ∈ p.support
    · exact hsT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hi)))
    · rw [Polynomial.notMem_support_iff.1 hi]; exact T.zero_mem
  -- the corresponding element of `Frac T`
  have hd0 : (⟨((d : D) : Ω), hdT⟩ : T) ∈ nonZeroDivisors T := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.coe_ne_zero d (Subtype.ext ?_)
    exact (congrArg Subtype.val h : _)
  let v : FractionRing T := IsLocalization.mk' (FractionRing T) (⟨(n : Ω), hnT⟩ : T) ⟨_, hd0⟩
  have hinjT : Function.Injective (Algebra.ofId T Ω) := Subtype.val_injective
  let LT : FractionRing T →ₐ[T] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId T Ω) hinjT
  have hLv : LT v = L (IsLocalization.mk' (FractionRing D) n d) := by
    simp only [LT, L, v, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
    rfl
  -- `v` is integral over `T`
  let pT : T[X] := ∑ i ∈ p.support, monomial i (⟨(p.coeff i : Ω), hcT i⟩ : T)
  have hpT : pT.map (algebraMap T Ω) = p.map (algebraMap D Ω) := by
    ext i
    simp only [pT, Polynomial.coeff_map, Polynomial.finsetSum_coeff, coeff_monomial,
      Finsupp.single_apply]
    rw [map_sum]
    simp only [apply_ite, map_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
  have hpTm : pT.Monic := by
    have h1 : (pT.map (algebraMap T Ω)).Monic := by rw [hpT]; exact hpm.map _
    rw [Monic, ← (FaithfulSMul.algebraMap_injective T Ω).eq_iff, map_one,
      ← leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective T Ω)]
    exact h1
  have hLw0 : aeval (L (IsLocalization.mk' (FractionRing D) n d)) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, aeval_def, hpw, map_zero]
  have hvint : IsIntegral T v := by
    refine (isIntegral_algHom_iff LT (RingHom.injective LT.toRingHom)).1 ⟨pT, hpTm, ?_⟩
    rw [← eval_map, hpT, eval_map, ← aeval_def, hLv]
    exact hLw0
  obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff (FractionRing T)).1 hT hvint
  refine ⟨⟨(t : Ω), hTD t.2⟩, ?_⟩
  apply (IsFractionRing.lift hinj).injective
  change L (algebraMap D (FractionRing D) ⟨(t : Ω), hTD t.2⟩) = L _
  rw [AlgHom.commutes, ← hLv, ← ht]
  change (t : Ω) = LT (algebraMap T (FractionRing T) t)
  rw [AlgHom.commutes]
  rfl

/-! ### Ind-étale subrings -/

/-- `H ⊆ Ω` is ind-étale over the subring `A`: every finite subset of `H` lies in an étale
`A`-subalgebra of `Ω` contained in `H` (as for embedded henselizations of `A`). -/
def IndEtaleIn (A H : Subring Ω) : Prop :=
  ∀ s : Finset Ω, (s : Set Ω) ⊆ H → ∃ B : Subalgebra A Ω, (s : Set Ω) ⊆ B ∧ (B : Set Ω) ⊆ H ∧
    Algebra.Etale A B

variable {A : Subring Ω}

/-- `isIntegrallyClosed_range` for subrings `A ⊆ Ω`. -/
theorem isIntegrallyClosed_range_subring (A : Subring Ω) [IsDomain A] [IsIntegrallyClosed A]
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Etale A S] (φ : S →ₐ[A] Ω) :
    IsIntegrallyClosed φ.range := by
  have : FaithfulSMul A Ω := ⟨fun {a b} h => Subtype.ext (by simpa using h 1)⟩
  exact isIntegrallyClosed_range (FractionRing A) φ

/-- Étale algebras have Zariski's main property at every prime. -/
theorem zariskisMainProperty_of_etale {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (p : Ideal S) [p.IsPrime] : Algebra.ZariskisMainProperty R p :=
  Algebra.ZariskisMainProperty.of_finiteType p

end StableAdams.HenselianJoin
