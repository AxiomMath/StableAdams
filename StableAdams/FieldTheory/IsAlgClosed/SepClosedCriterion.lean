module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A criterion for separable closedness

`isSepClosed_of_closedAt`: let `K ⊆ Ω` with `Ω` algebraically closed.  If every finite extension
`E/K` embeddable in `Ω` is *Kummer closed* (every nonzero element is an `ℓ`-th power whenever `E`
contains a primitive `ℓ`-th root of unity, `ℓ` prime) and, in characteristic `p`,
*Artin–Schreier closed* (`x ↦ x ^ p - x` is onto), then `K` is separably closed.

The proof: a nontrivial finite Galois extension has an automorphism `σ` of prime order `ℓ`
(Cauchy); over its fixed field, a Lagrange resolvent (Dedekind independence of characters)
produces a Kummer generator, resp. an Artin–Schreier generator, contradicting closedness.
-/

namespace StableAdams.HenselianJoin

open Polynomial Finset IntermediateField

universe u

section Dedekind

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Dedekind**: a combination `∑_{i<ℓ} aᵢ σⁱ` with `a₀ ≠ 0` of the powers of an automorphism
of order `ℓ` is not identically zero. -/
theorem exists_sum_pow_ne_zero (σ : L ≃ₐ[K] L) {ℓ : ℕ} (hσ : orderOf σ = ℓ) (a : ℕ → L)
    (ha : a 0 ≠ 0) (hℓ : 0 < ℓ) : ∃ c : L, ∑ i ∈ range ℓ, a i * (σ ^ i) c ≠ 0 := by
  by_contra hc
  push_neg at hc
  let v : Fin ℓ → (L →* L) := fun i => ((σ ^ (i : ℕ)).toAlgHom.toRingHom.toMonoidHom)
  have hv : Function.Injective v := by
    intro i j hij
    have : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
      ext x; exact DFunLike.congr_fun hij x
    exact Fin.ext (pow_injOn_Iio_orderOf (x := σ) (by rw [hσ]; exact i.2) (by rw [hσ]; exact j.2)
      this)
  have hli := (linearIndependent_monoidHom L L).comp v hv
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => a i) (by
    ext c
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : ∀ x : Fin ℓ, a x * (v x) c = a x * (σ ^ (x : ℕ)) c := fun x => rfl
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun i => a i * (σ ^ i) c)]
    exact hc c) ⟨0, hℓ⟩
  exact ha this

end Dedekind

section Resolvent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem sum_range_shift {M : Type*} [AddCommGroup M] (g : ℕ → M) (ℓ : ℕ) (h : g ℓ = g 0) :
    ∑ i ∈ range ℓ, g (i + 1) = ∑ i ∈ range ℓ, g i := by
  have h1 := Finset.sum_range_succ' g ℓ
  have h2 := Finset.sum_range_succ g ℓ
  rw [h1, h] at h2
  exact add_right_cancel h2

theorem mem_fixedField_zpowers {σ : L ≃ₐ[K] L} {x : L} :
    x ∈ fixedField (Subgroup.zpowers σ) ↔ σ x = x := by
  rw [mem_fixedField_iff]
  constructor
  · intro h; exact h σ (Subgroup.mem_zpowers σ)
  · intro h f hf
    have : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h
    have hle := (Subgroup.zpowers_le).2 this
    have := hle hf
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this

theorem pow_succ_apply (σ : L ≃ₐ[K] L) (i : ℕ) (x : L) : (σ ^ (i + 1)) x = σ ((σ ^ i) x) := by
  rw [pow_succ', AlgEquiv.mul_apply]

/-- **Kummer step**: an automorphism `σ` of prime order `ℓ` fixing a primitive `ℓ`-th root of
unity `ζ` yields, over its fixed field, a non-`ℓ`-th power. -/
theorem kummer_contra (σ : L ≃ₐ[K] L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hσ : orderOf σ = ℓ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ ℓ) (hσζ : σ ζ = ζ)
    (hK : ∀ ζ' : fixedField (Subgroup.zpowers σ), IsPrimitiveRoot ζ' ℓ →
      ∀ a : fixedField (Subgroup.zpowers σ), a ≠ 0 → ∃ x, x ^ ℓ = a) : False := by
  obtain ⟨c, hc⟩ := exists_sum_pow_ne_zero σ hσ (fun i => ζ ^ i) (by simp) hℓ.pos
  set α := ∑ i ∈ range ℓ, ζ ^ i * (σ ^ i) c with hα
  have hσℓ : σ ^ ℓ = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hσα : σ α * ζ = α := by
    rw [hα, map_sum, Finset.sum_mul]
    have : ∀ i ∈ range ℓ, σ (ζ ^ i * (σ ^ i) c) * ζ = ζ ^ (i + 1) * (σ ^ (i + 1)) c := by
      intro i _
      rw [map_mul, map_pow, hσζ, pow_succ_apply]; ring
    rw [Finset.sum_congr rfl this]
    exact sum_range_shift (fun j => ζ ^ j * (σ ^ j) c) ℓ (by simp [hζ.pow_eq_one, hσℓ])
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hℓ.ne_zero
  have hαℓ : σ (α ^ ℓ) = α ^ ℓ := by
    rw [map_pow]
    have : (σ α) ^ ℓ * ζ ^ ℓ = α ^ ℓ := by rw [← mul_pow, hσα]
    rwa [hζ.pow_eq_one, mul_one] at this
  have hζE : ζ ∈ fixedField (Subgroup.zpowers σ) := mem_fixedField_zpowers.2 hσζ
  have hαE : α ^ ℓ ∈ fixedField (Subgroup.zpowers σ) := mem_fixedField_zpowers.2 hαℓ
  have hζ' : IsPrimitiveRoot (⟨ζ, hζE⟩ : fixedField (Subgroup.zpowers σ)) ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := (fixedField (Subgroup.zpowers σ)).val)
      (by exact hζ) Subtype.val_injective
  obtain ⟨x, hx⟩ := hK _ hζ' ⟨α ^ ℓ, hαE⟩ (by
    intro h; exact hc (pow_eq_zero_iff hℓ.ne_zero |>.1 (congrArg Subtype.val h)))
  have hx' : (x : L) ^ ℓ = α ^ ℓ := congrArg Subtype.val hx
  have hx0 : (x : L) ≠ 0 := by
    intro h; rw [h, zero_pow hℓ.ne_zero] at hx'; exact hc (pow_eq_zero_iff hℓ.ne_zero |>.1 hx'.symm)
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := α / x) (by rw [div_pow, ← hx', div_self
    (pow_ne_zero _ hx0)])
  have hαx : α = x * ζ ^ j := by rw [hj]; field_simp
  have hσα' : σ α = α := by
    rw [hαx, map_mul, map_pow, hσζ, mem_fixedField_zpowers.1 x.2]
  rw [hσα'] at hσα
  have : ζ = 1 := by
    have := hσα
    calc ζ = α * ζ / α := by field_simp
      _ = 1 := by rw [this, div_self hc]
  exact hζ.ne_one hℓ.one_lt this

/-- **Artin–Schreier step**: in characteristic `p`, an automorphism of order `p` yields, over its
fixed field, an element not of the form `x ^ p - x`. -/
theorem artinSchreier_contra (p : ℕ) [hp : Fact p.Prime] [CharP L p] (σ : L ≃ₐ[K] L)
    (hσ : orderOf σ = p)
    (hA : ∀ a : fixedField (Subgroup.zpowers σ), ∃ x, x ^ p - x = a) : False := by
  obtain ⟨c, hc⟩ := exists_sum_pow_ne_zero σ hσ (fun _ => 1) one_ne_zero hp.out.pos
  simp only [one_mul] at hc
  set s := ∑ i ∈ range p, (σ ^ i) c with hsdef
  have hσp : σ ^ p = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hσs : σ s = s := by
    rw [hsdef, map_sum]
    have : ∀ i ∈ range p, σ ((σ ^ i) c) = (σ ^ (i + 1)) c := fun i _ => (pow_succ_apply σ i c).symm
    rw [Finset.sum_congr rfl this]
    exact sum_range_shift (fun j => (σ ^ j) c) p (by simp [hσp])
  set t := ∑ i ∈ range p, (i : L) * (σ ^ i) c with htdef
  have hσt : σ t = t - s := by
    rw [htdef, map_sum]
    have : ∀ i ∈ range p, σ ((i : L) * (σ ^ i) c) =
        (((i + 1 : ℕ) : L) - 1) * (σ ^ (i + 1)) c := by
      intro i _
      rw [map_mul, map_natCast, pow_succ_apply]; push_cast; ring
    rw [Finset.sum_congr rfl this]
    rw [sum_range_shift (fun j => (((j : ℕ) : L) - 1) * (σ ^ j) c) p (by simp [hσp])]
    rw [hsdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  set y := t / s with hydef
  have hσy : σ y = y - 1 := by
    rw [hydef, map_div₀, hσt, hσs]; field_simp
  have hσa : σ (y ^ p - y) = y ^ p - y := by
    rw [map_sub, map_pow, hσy, sub_pow_char]; ring
  obtain ⟨x, hx⟩ := hA ⟨y ^ p - y, mem_fixedField_zpowers.2 hσa⟩
  have hx' : (x : L) ^ p - x = y ^ p - y := congrArg Subtype.val hx
  have hz : (y - x) ^ p = y - x := by
    rw [sub_pow_char]; linear_combination -hx'
  have hzb : y - x ∈ (⊥ : Subfield L) := (Subfield.mem_bot_iff_pow_eq_self L p).2 hz
  have hσz : σ (y - x) = y - x := by
    have hle : (⊥ : Subfield L) ≤ (σ : L →+* L).eqLocusField (RingHom.id L) := bot_le
    exact hle hzb
  rw [map_sub, hσy, mem_fixedField_zpowers.1 x.2] at hσz
  have : (1 : L) = 0 := by linear_combination -hσz
  exact one_ne_zero this

end Resolvent

section Criterion

variable (K Ω : Type u) [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

/-- Cauchy's theorem for a finite group, in `Nat.card` form. -/
theorem exists_orderOf_eq_prime {G : Type*} [Group G] [Finite G] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℓ ∣ Nat.card G) : ∃ g : G, orderOf g = ℓ := by
  haveI := Fintype.ofFinite G
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Nat.card_eq_fintype_card] at h
  exact exists_prime_orderOf_dvd_card ℓ h

/-- **The criterion for separable closedness.** -/
theorem isSepClosed_of_closedAt
    (hK : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E], (E →ₐ[K] Ω) →
      ∀ ℓ : ℕ, ℓ.Prime → ∀ ζ : E, IsPrimitiveRoot ζ ℓ → ∀ a : E, a ≠ 0 → ∃ x : E, x ^ ℓ = a)
    (hA : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E], (E →ₐ[K] Ω) →
      ∀ p : ℕ, p.Prime → CharP K p → ∀ a : E, ∃ x : E, x ^ p - x = a) :
    IsSepClosed K := by
  classical
  refine IsSepClosed.of_exists_root _ fun f hfm hfi hfs => ?_
  by_contra hno
  push_neg at hno
  have hf0 : f ≠ 0 := hfm.ne_zero
  -- the splitting field `L` of `f` in `Ω`
  set L : IntermediateField K Ω := adjoin K (f.rootSet Ω) with hLdef
  have hsplit : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  haveI hLs : f.IsSplittingField K L := adjoin_rootSet_isSplittingField hsplit
  haveI : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  haveI : IsGalois K L := IsGalois.of_separable_splitting_field hfs
  -- `[L : K] ≠ 1`
  have hL1 : Module.finrank K L ≠ 1 := by
    intro h1
    have hbot := (IntermediateField.finrank_eq_one_iff).1 h1
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap K Ω)) (by
      rw [degree_map]; exact (degree_pos_of_irreducible hfi).ne')
    have hαL : α ∈ L := subset_adjoin _ _ (by
      rw [mem_rootSet]; exact ⟨hf0, by rwa [IsRoot, eval_map_algebraMap] at hα⟩)
    rw [hbot, IntermediateField.mem_bot] at hαL
    obtain ⟨k, rfl⟩ := hαL
    apply hno k
    have := hα
    rw [IsRoot, eval_map, eval₂_hom] at this
    exact (algebraMap K Ω).injective (by rw [this, map_zero])
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hL1
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hch : CharP K ℓ
  · -- Artin–Schreier case
    obtain ⟨σ, hσ⟩ := exists_orderOf_eq_prime hℓ (G := Gal(L/K))
      (by rw [IsGalois.card_aut_eq_finrank]; exact hℓd)
    haveI : CharP L ℓ := charP_of_injective_algebraMap (algebraMap K L).injective ℓ
    let E := fixedField (Subgroup.zpowers σ)
    exact artinSchreier_contra ℓ σ hσ (hA E (L.val.comp E.val) ℓ hℓ hch)
  · -- Kummer case
    have hℓK : (ℓ : K) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff K (ringChar K)] at h
      rcases (Nat.dvd_prime hℓ).1 h with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · exact hch (ringChar.of_eq h1)
    have hℓΩ : (ℓ : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]; exact (_root_.map_ne_zero _).2 hℓK
    haveI : NeZero (ℓ : Ω) := ⟨hℓΩ⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ℓ
    set g : K[X] := f * (X ^ ℓ - 1) with hgdef
    have hX0 : (X ^ ℓ - 1 : K[X]) ≠ 0 := by
      simpa using X_pow_sub_C_ne_zero hℓ.pos (1 : K)
    have hg0 : g ≠ 0 := mul_ne_zero hf0 hX0
    set L₂ : IntermediateField K Ω := adjoin K (g.rootSet Ω) with hL₂def
    haveI : g.IsSplittingField K L₂ := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    haveI : FiniteDimensional K L₂ := IsSplittingField.finiteDimensional L₂ g
    haveI : Normal K L₂ := Normal.of_isSplittingField g
    have hsepX : (X ^ ℓ - 1 : K[X]).Separable := by
      simpa using separable_X_pow_sub_C (1 : K) hℓK one_ne_zero
    haveI : Algebra.IsSeparable K L₂ := by
      rw [hL₂def, isSeparable_adjoin_iff_isSeparable]
      intro x hx
      rw [mem_rootSet, hgdef, aeval_mul, mul_eq_zero] at hx
      rcases hx.2 with h | h
      · exact hfs.of_dvd (minpoly.dvd K x h)
      · exact hsepX.of_dvd (minpoly.dvd K x h)
    haveI : IsGalois K L₂ := ⟨⟩
    have hLL₂ : L ≤ L₂ := by
      refine adjoin.mono K _ _ fun x hx => ?_
      rw [mem_rootSet] at hx ⊢
      exact ⟨hg0, by rw [hgdef, aeval_mul, hx.2, zero_mul]⟩
    have hζL₂ : ζ ∈ L₂ := subset_adjoin _ _ (by
      rw [mem_rootSet]
      refine ⟨hg0, ?_⟩
      rw [hgdef, aeval_mul]
      simp [hζ.pow_eq_one])
    set ζ₂ : L₂ := ⟨ζ, hζL₂⟩
    have hζ₂ : IsPrimitiveRoot ζ₂ ℓ :=
      IsPrimitiveRoot.of_map_of_injective (f := L₂.val) hζ Subtype.val_injective
    set K' : IntermediateField K L₂ := K⟮ζ₂⟯
    have hint : IsIntegral K ζ₂ := Algebra.IsIntegral.isIntegral ζ₂
    have hdeg : Module.finrank K K' < ℓ := by
      rw [adjoin.finrank hint]
      have hc : aeval ζ₂ (cyclotomic ℓ K) = 0 := by
        rw [aeval_def, ← eval_map, map_cyclotomic]
        exact hζ₂.isRoot_cyclotomic hℓ.pos
      have := natDegree_le_of_dvd (minpoly.dvd K ζ₂ hc) (cyclotomic_ne_zero ℓ K)
      rw [natDegree_cyclotomic, Nat.totient_prime hℓ] at this
      have := hℓ.two_le
      omega
    have hpos : 0 < Module.finrank K K' := Module.finrank_pos
    have hdvd : ℓ ∣ Module.finrank K K' * Module.finrank K' L₂ := by
      rw [Module.finrank_mul_finrank]
      exact hℓd.trans (finrank_dvd_of_le_right hLL₂)
    have hdvd' : ℓ ∣ Nat.card K'.fixingSubgroup := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank]
      refine ((Nat.Prime.dvd_mul hℓ).1 hdvd).resolve_left fun h => ?_
      exact absurd (Nat.le_of_dvd hpos h) (not_le.2 hdeg)
    obtain ⟨τ, hτ⟩ := exists_orderOf_eq_prime hℓ hdvd'
    have hσ : orderOf (τ : Gal(L₂/K)) = ℓ := by rw [Subgroup.orderOf_coe, hτ]
    have hσζ : (τ : Gal(L₂/K)) ζ₂ = ζ₂ :=
      (mem_fixingSubgroup_iff _ _).1 τ.2 ζ₂ (mem_adjoin_simple_self K ζ₂)
    let E := fixedField (Subgroup.zpowers (τ : Gal(L₂/K)))
    exact kummer_contra (τ : Gal(L₂/K)) hℓ hσ hζ₂ hσζ
      (fun ζ' hζ' a ha => hK E (L₂.val.comp E.val) ℓ hℓ ζ' hζ' a ha)

end Criterion

end StableAdams.HenselianJoin
