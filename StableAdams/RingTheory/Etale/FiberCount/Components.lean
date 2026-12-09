module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.RingTheory.Etale.FiberCount.DedekindBase
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import StableAdams.RingTheory.Etale.FiberCount.FiniteEtaleFiber
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.RingTheory.Etale.FiberCount.GenericCount
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import StableAdams.AlgebraicGeometry.Analytification.ZariskiDense
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of finite étale algebras over normal bases

Let `A` be an integrally closed domain of finite type over `ℂ` and `S` a finite étale `A`-algebra.

* `algebraMap_notMem_minimalPrime`: minimal primes of `S` meet `A` trivially. `S` is flat, hence
  torsion-free, and minimal primes consist of zero divisors.
* `exists_mem_sup`: two distinct minimal primes have sum containing a nonzero element of `A`.
* `exists_ne_zero_point`: a nonzero element of `A` is nonzero at some complex point.
* **`subsingleton_minimalPrimes`**: if `AffPt S` is preconnected, then `S` has at most one minimal
  prime. Every fibre has `rank S` points (`card_fibPt_eq_finrank_of_etale`). Each component `S ⧸ 𝔭`
  has at most `[Frac(S⧸𝔭) : Frac A]` points in each fibre, with equality at generic points
  (`exists_generic_card`). Comparing generic and arbitrary fibres shows the components have no common
  complex point. They are then finitely many disjoint closed sets covering a preconnected space.
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

section

variable {A S : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing S] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S]

/-- A nonzero element of a domain of finite type over `ℂ` is nonzero at some complex point. -/
theorem exists_ne_zero_point {f : A} (hf : f ≠ 0) : ∃ z : AffPt A, z f ≠ 0 := by
  have hd := dense_ne_zero (B := A) hf
  have : Nonempty (AffPt A) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    obtain ⟨χ, -⟩ := exists_algHom_ker_eq M
    exact ⟨χ⟩
  obtain ⟨z, hz⟩ := hd.nonempty
  exact ⟨z, hz⟩

omit [Algebra.FiniteType ℂ A] [Algebra ℂ A] [Algebra ℂ S] [IsScalarTower ℂ A S] in
/-- **Minimal primes of a torsion-free algebra meet the base trivially.** -/
theorem algebraMap_notMem_minimalPrime [Module.IsTorsionFree A S] {p : Ideal S}
    (hp : p ∈ minimalPrimes S) {a : A} (ha : a ≠ 0) : algebraMap A S a ∉ p := by
  intro hmem
  have hreg : IsRegular a := IsRegular.of_ne_zero ha
  have hnzd : algebraMap A S a ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have : a • y = 0 := by rw [Algebra.smul_def]; exact hy
      exact (hreg.smul_eq_zero_iff_right).1 this
    · have : a • y = 0 := by rw [Algebra.smul_def, mul_comm]; exact hy
      exact (hreg.smul_eq_zero_iff_right).1 this
  exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hmem hnzd

omit [Algebra.FiniteType ℂ A] [Algebra ℂ A] [Algebra ℂ S] [IsScalarTower ℂ A S] in
/-- `A → S ⧸ 𝔭` is injective for minimal primes `𝔭`. -/
theorem injective_algebraMap_quot_minimalPrime [Module.IsTorsionFree A S] {p : Ideal S}
    (hp : p ∈ minimalPrimes S) : Function.Injective (algebraMap A (S ⧸ p)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  apply algebraMap_notMem_minimalPrime hp ha0
  rw [IsScalarTower.algebraMap_apply A S (S ⧸ p), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at ha
  exact ha

omit [IsDomain A] [Algebra.FiniteType ℂ A] [Algebra ℂ A] [Algebra ℂ S] [IsScalarTower ℂ A S] in
/-- **Two distinct minimal primes have sum meeting `A ∖ 0`.** -/
theorem exists_mem_sup [Module.IsTorsionFree A S] [Module.Finite A S] {p q : Ideal S}
    (hp : p ∈ minimalPrimes S) (hq : q ∈ minimalPrimes S) (hpq : p ≠ q) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A S a ∈ p ⊔ q := by
  have : p.IsPrime := hp.1.1
  have hqp : ¬ q ≤ p := fun h => hpq (le_antisymm (hp.2 ⟨hq.1.1, bot_le⟩ h) h)
  obtain ⟨s, hsq, hsp⟩ := Set.not_subset.1 hqp
  have hs0 : Ideal.Quotient.mk p s ≠ 0 := fun h => hsp (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hint : IsIntegral A (Ideal.Quotient.mk p s) := Algebra.IsIntegral.isIntegral _
  obtain ⟨b, a, ha, hab⟩ := exists_mul_eq_base hs0 hint
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, ha, ?_⟩
  have h1 : s * b' - algebraMap A S a ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hab,
      IsScalarTower.algebraMap_apply A S (S ⧸ p), Ideal.Quotient.algebraMap_eq, sub_self]
  have h2 : algebraMap A S a = s * b' - (s * b' - algebraMap A S a) := by ring
  rw [h2]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (q.mul_mem_right _ hsq)) (Ideal.mem_sup_left h1)

variable [IsIntegrallyClosed A]

set_option synthInstance.maxHeartbeats 400000 in
/-- Fibre counts of a component. -/
theorem component_counts [Module.IsTorsionFree A S] [Module.Finite A S] {p : Ideal S}
    (hp : p ∈ minimalPrimes S) :
    ∃ dp : ℕ, (∃ r : A, r ≠ 0 ∧ ∀ z : AffPt A, z r ≠ 0 → Nat.card (FibPt (C := S ⧸ p) z) = dp) ∧
      ∀ z : AffPt A, Nat.card (FibPt (C := S ⧸ p) z) ≤ dp := by
  have : p.IsPrime := hp.1.1
  have : FaithfulSMul A (S ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective A (S ⧸ p)).2 (injective_algebraMap_quot_minimalPrime hp)
  obtain ⟨r, hr, hgen⟩ := exists_generic_card (A := A) (C := S ⧸ p)
  exact ⟨_, ⟨r, hr, hgen⟩, fun z => card_fibPt_le_finrank z⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **A finite étale algebra over a normal base with preconnected points has at most one minimal
prime.** -/
theorem subsingleton_minimalPrimes [Module.Finite A S] [Algebra.Etale A S]
    [PreconnectedSpace (AffPt S)] : (minimalPrimes S).Subsingleton := by
  classical
  have : Module.IsTorsionFree A S := inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing S := IsNoetherianRing.of_finite A S
  have : Algebra.FiniteType ℂ S := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hfinP := minimalPrimes.finite_of_isNoetherianRing S
  let I := ↥(minimalPrimes S)
  have : Fintype I := hfinP.fintype
  have hprime : ∀ i : I, (i : Ideal S).IsPrime := fun i => i.2.1.1
  -- fibre maps from the components
  let ι (i : I) (z : AffPt A) : FibPt (C := S ⧸ (i : Ideal S)) z → FibPt (C := S) z := fun w =>
    ⟨w.1.comp (Ideal.Quotient.mkₐ ℂ (i : Ideal S)), by
      ext a
      exact congrArg (fun χ : AffPt A => χ a) w.2⟩
  have hιinj : ∀ i z, Function.Injective (ι i z) := by
    intro i z w₁ w₂ h
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun t : FibPt (C := S) z => t.1 s) h
  have hιker : ∀ (i : I) z (w : FibPt (C := S ⧸ (i : Ideal S)) z), (i : Ideal S) ≤ RingHom.ker (ι i z w).1 := by
    intro i z w s hs
    change w.1 (Ideal.Quotient.mk _ s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero]
  have hιsurj : ∀ (i : I) z (t : FibPt (C := S) z), (i : Ideal S) ≤ RingHom.ker t.1 → ∃ w, ι i z w = t := by
    intro i z t hle
    let w₀ : (S ⧸ (i : Ideal S)) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ (i : Ideal S) t.1 fun s hs => hle hs
    refine ⟨⟨w₀, ?_⟩, Subtype.ext (AlgHom.ext fun s => rfl)⟩
    ext a
    exact congrArg (fun χ : AffPt A => χ a) t.2
  have hcover : ∀ (z : AffPt A) (t : FibPt (C := S) z), ∃ i : I, (i : Ideal S) ≤ RingHom.ker t.1 := by
    intro z t
    have : (RingHom.ker t.1).IsPrime := RingHom.ker_isPrime _
    obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ RingHom.ker t.1)
    exact ⟨⟨p, hp⟩, hpk⟩
  -- counts of the components
  choose dp hgen hle using fun i : I => component_counts (A := A) (S := S) i.2
  choose r hr hrgen using hgen
  choose a ha hamem using fun (i j : I) (h : i ≠ j) =>
    exists_mem_sup (A := A) i.2 j.2 (fun e => h (Subtype.ext e))
  set f : A := (∏ i, r i) * ∏ i, ∏ j, (if h : i = j then 1 else a i j h)
  have hf : f ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hr i) ?_
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split_ifs with h
    · exact one_ne_zero
    · exact ha i j h
  -- the point counts
  have hfin : ∀ z : AffPt A, Finite (FibPt (C := S) z) := fun z => finite_fibPt z
  have hft : ∀ z : AffPt A, Fintype (FibPt (C := S) z) := fun z => Fintype.ofFinite _
  let N (z : AffPt A) (t : FibPt (C := S) z) : ℕ :=
    (Finset.univ.filter fun i : I => (i : Ideal S) ≤ RingHom.ker t.1).card
  have hN1 : ∀ (z : AffPt A) (t : FibPt (C := S) z), 1 ≤ N z t := by
    intro z t
    obtain ⟨i, hi⟩ := hcover z t
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hdouble : ∀ z : AffPt A, ∑ i : I, Nat.card (FibPt (C := S ⧸ (i : Ideal S)) z) =
      ∑ t : FibPt (C := S) z, N z t := by
    intro z
    have hcardi : ∀ i : I, Nat.card (FibPt (C := S ⧸ (i : Ideal S)) z) =
        (Finset.univ.filter fun t : FibPt (C := S) z => (i : Ideal S) ≤ RingHom.ker t.1).card := by
      intro i
      have : Finite (FibPt (C := S ⧸ (i : Ideal S)) z) := finite_fibPt z
      let _ : Fintype (FibPt (C := S ⧸ (i : Ideal S)) z) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← Finset.card_image_of_injective _ (hιinj i z)]
      congr 1
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨w, hw⟩ => hw ▸ hιker i z w, fun h => hιsurj i z t h⟩
    simp only [hcardi, N, Finset.card_filter]
    exact Finset.sum_comm
  have hcardS : ∀ z : AffPt A, ∑ t : FibPt (C := S) z, (1 : ℕ) = Module.finrank A S := by
    intro z
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
      card_fibPt_eq_finrank_of_etale]
  have hpt : ∀ (z : AffPt A) (t : FibPt (C := S) z) (x : A), t.1 (algebraMap A S x) = z x :=
    fun z t x => congrArg (fun χ : AffPt A => χ x) t.2
  -- the generic point
  obtain ⟨z₀, hz₀⟩ := exists_ne_zero_point hf
  rw [map_mul, map_prod, map_prod] at hz₀
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz₀
  have hz₀r : ∀ i, z₀ (r i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  have hz₀a : ∀ (i j : I) (h : i ≠ j), z₀ (a i j h) ≠ 0 := by
    intro i j h
    have h3 := Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ _)
    rw [map_prod] at h3
    have := Finset.prod_ne_zero_iff.1 h3 j (Finset.mem_univ _)
    simpa [h] using this
  have hN₀ : ∀ t : FibPt (C := S) z₀, N z₀ t = 1 := by
    intro t
    refine le_antisymm (Finset.card_le_one.2 fun i hi j hj => ?_) (hN1 z₀ t)
    by_contra hij
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    have hmem : algebraMap A S (a i j hij) ∈ RingHom.ker t.1 := sup_le hi' hj' (hamem i j hij)
    rw [RingHom.mem_ker, hpt] at hmem
    exact hz₀a i j hij hmem
  have hsum : ∑ i : I, dp i = Module.finrank A S := by
    rw [← hcardS z₀]
    have : ∀ i : I, dp i = Nat.card (FibPt (C := S ⧸ (i : Ideal S)) z₀) :=
      fun i => (hrgen i z₀ (hz₀r i)).symm
    simp only [this]
    rw [hdouble z₀]
    exact Finset.sum_congr rfl fun t _ => hN₀ t
  -- at every point
  have hN : ∀ (z : AffPt A) (t : FibPt (C := S) z), N z t = 1 := by
    intro z
    have hle' : ∑ t : FibPt (C := S) z, N z t ≤ ∑ t : FibPt (C := S) z, (1 : ℕ) := by
      rw [← hdouble z, hcardS z, ← hsum]
      exact Finset.sum_le_sum fun i _ => hle i z
    have heq := le_antisymm hle' (Finset.sum_le_sum fun t _ => hN1 z t)
    intro t
    exact ((Finset.sum_eq_sum_iff_of_le fun t _ => hN1 z t).1 heq.symm t (Finset.mem_univ _)).symm
  have hdisj : ∀ (w : AffPt S) (i j : I), (i : Ideal S) ≤ RingHom.ker w →
      (j : Ideal S) ≤ RingHom.ker w → i = j := by
    intro w i j hi hj
    let z := AffPt.comap (φAC A S) w
    let t : FibPt (C := S) z := ⟨w, rfl⟩
    have := hN z t
    exact Finset.card_le_one.1 this.le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) j
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  -- topology
  let V (i : I) : Set (AffPt S) := {w | (i : Ideal S) ≤ RingHom.ker w}
  have hVc : ∀ i, IsClosed (V i) := by
    intro i
    have : V i = ⋂ s ∈ (i : Ideal S), {w : AffPt S | w s = 0} := by
      ext w
      simp only [V, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h s hs => h hs, fun h s hs => h s hs⟩
    rw [this]
    exact isClosed_biInter fun s _ => isClosed_eq (AffPt.continuous_apply s) continuous_const
  have hVne : ∀ i, (V i).Nonempty := by
    intro i
    have : (i : Ideal S).IsPrime := hprime i
    have : Algebra.FiniteType ℂ (S ⧸ (i : Ideal S)) := inferInstance
    obtain ⟨χ, -⟩ := exists_ne_zero_point (A := S ⧸ (i : Ideal S)) one_ne_zero
    refine ⟨χ.comp (Ideal.Quotient.mkₐ ℂ (i : Ideal S)), fun s hs => ?_⟩
    change χ (Ideal.Quotient.mk _ s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero]
  intro p hp q hq
  by_contra hpq
  let ip : I := ⟨p, hp⟩
  let iq : I := ⟨q, hq⟩
  have hne : ip ≠ iq := fun h => hpq (congrArg Subtype.val h)
  have hcompl : (V ip)ᶜ = ⋃ j ∈ (Finset.univ.filter fun j : I => j ≠ ip), V j := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      obtain ⟨j, hj⟩ := hcover (AffPt.comap (φAC A S) w) ⟨w, rfl⟩
      exact ⟨j, fun h => hw (h ▸ hj), hj⟩
    · rintro ⟨j, hj, hjw⟩ hw
      exact hj (hdisj w j ip hjw hw)
  have hopen : IsOpen (V ip) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_biUnion_finset fun j _ => hVc j
  rcases isClopen_iff.1 ⟨hVc ip, hopen⟩ with h | h
  · exact (hVne ip).ne_empty h
  · obtain ⟨w, hw⟩ := hVne iq
    have hw' : w ∈ V ip := h ▸ Set.mem_univ w
    exact hne (hdisj w ip iq hw' hw)

end

end Artin

end StableAdams.EtaleHomotopyType
