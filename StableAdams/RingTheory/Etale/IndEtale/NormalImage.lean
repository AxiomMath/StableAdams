module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Images of étale algebras over a normal domain are normal

`exists_eq_includeLeft_of_isIntegral`: for `A` an integrally closed domain with fraction field
`K` and `S` a smooth (e.g. étale) `A`-algebra, every element of `S ⊗[A] K` integral over `S`
lies in the image of `S` (Mathlib's smooth base change of integral closure,
`TensorProduct.toIntegralClosure_bijective_of_smooth`, with `integralClosure A K = ⊥`).
-/

namespace StableAdams.HenselianJoin

open Polynomial TensorProduct

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
  {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- **Smooth algebras over a normal domain are integrally closed in `S ⊗[A] K`.** -/
theorem exists_eq_includeLeft_of_isIntegral (z : S ⊗[A] K) (hz : IsIntegral S z) :
    ∃ s : S, z = s ⊗ₜ 1 := by
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := S)
    (B := K)).2 ⟨z, hz⟩
  have hb : ∀ b : integralClosure A K, ∃ a : A, (b : K) = algebraMap A K a := fun b => by
    have : (b : K) ∈ (⊥ : Subalgebra A K) := by
      rw [← IsIntegrallyClosed.integralClosure_eq_bot A K]; exact b.2
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
    exact ⟨a, ha.symm⟩
  have key : ∀ w : S ⊗[A] integralClosure A K, ∃ s : S,
      ((TensorProduct.toIntegralClosure A S K w : integralClosure S (S ⊗[A] K)) : S ⊗[A] K) =
        s ⊗ₜ 1 := by
    intro w
    induction w with
    | tmul x b =>
      obtain ⟨a, ha⟩ := hb b
      refine ⟨a • x, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.coe_val, ha]
      rw [TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, by rw [map_add, Subalgebra.coe_add, hs, ht, TensorProduct.add_tmul]⟩
  obtain ⟨s, hs⟩ := key w
  exact ⟨s, by rw [← hs, hw]⟩

/-- The same, for `K ⊗[A] S`, in polynomial form. -/
theorem exists_eq_tmul_one_of_root (z : K ⊗[A] S) (P : S[X]) (hP : P.Monic)
    (hz : (P.map (Algebra.TensorProduct.includeRight : S →ₐ[A] K ⊗[A] S).toRingHom).eval z = 0) :
    ∃ s : S, z = 1 ⊗ₜ s := by
  let c := Algebra.TensorProduct.comm A K S
  have hint : IsIntegral S (c z) := by
    refine ⟨P, hP, ?_⟩
    have h1 : (algebraMap S (S ⊗[A] K)) = c.toRingHom.comp
        (Algebra.TensorProduct.includeRight : S →ₐ[A] K ⊗[A] S).toRingHom := by
      ext s; simp [c, Algebra.TensorProduct.algebraMap_apply]
    rw [h1]
    have h2 := (Polynomial.hom_eval₂ P
      (Algebra.TensorProduct.includeRight : S →ₐ[A] K ⊗[A] S).toRingHom c.toRingEquiv.toRingHom z)
    rw [Polynomial.eval_map] at hz
    rw [hz, map_zero] at h2
    exact h2.symm
  obtain ⟨s, hs⟩ := exists_eq_includeLeft_of_isIntegral K (c z) hint
  refine ⟨s, ?_⟩
  apply c.injective
  rw [hs]; simp [c]

section Field

variable {Ω : Type u} [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω] [Algebra.Etale A S]
  (φ : S →ₐ[A] Ω)

/-- `K → Ω`, the fraction field of `A` inside `Ω`. -/
noncomputable abbrev fracMap : K →ₐ[A] Ω :=
  IsFractionRing.liftAlgHom (g := Algebra.ofId A Ω) (FaithfulSMul.algebraMap_injective A Ω)

/-- `K ⊗[A] S → Ω`. -/
noncomputable abbrev tensorMap : K ⊗[A] S →ₐ[A] Ω :=
  Algebra.TensorProduct.productMap (fracMap K) φ

omit [Algebra.Smooth A S] in
theorem isArtinianRing_tensor : IsArtinianRing (K ⊗[A] S) ∧ IsReduced (K ⊗[A] S) := by
  have : Algebra.Etale K (K ⊗[A] S) := inferInstance
  have : Algebra.EssFiniteType K (K ⊗[A] S) := inferInstance
  have hred : IsReduced (K ⊗[A] S) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[A] S)
  have : Module.Finite K (K ⊗[A] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[A] S)
  exact ⟨IsArtinianRing.of_finite K (K ⊗[A] S), hred⟩

/-- The idempotent cutting out the component `K ⊗[A] S → Ω`. -/
theorem exists_idempotent_tensorMap :
    ∃ e : K ⊗[A] S, IsIdempotentElem e ∧ tensorMap K φ e = 1 ∧
      ∀ y, tensorMap K φ y = 0 → e * y = 0 := by
  classical
  obtain ⟨hart, hred⟩ := isArtinianRing_tensor (A := A) K (S := S)
  set R := K ⊗[A] S
  set N := RingHom.ker (tensorMap K φ).toRingHom
  have hNp : N.IsPrime := RingHom.ker_isPrime _
  have hNm : N.IsMaximal := IsArtinianRing.isMaximal_of_isPrime N
  let ε := IsArtinianRing.equivPi R
  let n : MaximalSpectrum R := ⟨N, hNm⟩
  refine ⟨ε.symm (Pi.single n 1), ?_, ?_, fun y hy => ?_⟩
  · rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, mul_one]
  · have h1 : ε.symm (Pi.single n 1) - 1 ∈ N := by
      have h2 := congrFun (ε.apply_symm_apply (Pi.single n 1)) n
      rw [IsArtinianRing.equivPi_apply, Pi.single_eq_same] at h2
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h2, map_one, sub_self]
    have : tensorMap K φ (ε.symm (Pi.single n 1) - 1) = 0 := h1
    rwa [map_sub, map_one, sub_eq_zero] at this
  · apply ε.injective
    funext m
    rw [map_mul, ε.apply_symm_apply, map_zero, Pi.mul_apply, Pi.zero_apply]
    by_cases hm : m = n
    · subst hm
      rw [IsArtinianRing.equivPi_apply, Ideal.Quotient.eq_zero_iff_mem.2 hy, mul_zero]
    · rw [Pi.single_eq_of_ne hm, zero_mul]

omit [IsDomain A] [IsIntegrallyClosed A] [Algebra.Smooth A S] [FaithfulSMul A Ω]
  [Algebra.Etale A S] in
theorem eval_idempotent_mul {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) (y : R)
    (Q : R[X]) : (Q.eval (e * y)) = e * Q.eval y + (1 - e) * Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, eval_add, hp, hq, coeff_add]; ring
  | monomial n a =>
    cases n with
    | zero => simp; ring
    | succ k =>
      rw [eval_monomial, eval_monomial, coeff_monomial_apply, ite_eq_right (by omega), mul_pow, he.pow_succ_eq]
      ring

omit [IsDomain A] [IsIntegrallyClosed A] [Algebra.Smooth A S] [FaithfulSMul A Ω]
  [Algebra.Etale A S] in
theorem tensorMap_tmul_one (s : S) [FaithfulSMul A Ω] : tensorMap K φ (1 ⊗ₜ s) = φ s := by
  simp [tensorMap, Algebra.TensorProduct.productMap_apply_tmul]

/-- **Key step**: elements of `φ_K(K ⊗[A] S) ⊆ Ω` integral over `φ(S)` lie in `φ(S)`. -/
theorem mem_range_of_isIntegral (x : Ω) (hxF : x ∈ (tensorMap K φ).range)
    (hx : IsIntegral φ.range x) : x ∈ φ.range := by
  obtain ⟨y, rfl⟩ := hxF
  obtain ⟨p, hpm, hpx⟩ := hx
  -- lift the integral equation to `S`
  have hlift : p ∈ lifts (φ.rangeRestrict : S →+* φ.range) :=
    (lifts_iff_coeff_lifts _).2 fun _ => φ.rangeRestrict_surjective _
  obtain ⟨P, hPp, -, hPm⟩ := lifts_and_natDegree_eq_and_monic hlift hpm
  set iR : S →ₐ[A] K ⊗[A] S := Algebra.TensorProduct.includeRight
  have hcomp : (tensorMap K φ).toRingHom.comp iR.toRingHom = φ.toRingHom := by
    ext s; exact tensorMap_tmul_one K φ s
  -- `Q(y) ∈ ker φ_K`
  have h1 : tensorMap K φ ((P.map iR.toRingHom).eval y) = 0 := by
    have := Polynomial.hom_eval₂ P iR.toRingHom (tensorMap K φ).toRingHom y
    rw [← Polynomial.eval_map] at this
    change (tensorMap K φ).toRingHom _ = 0
    rw [this, hcomp]
    have h3 : φ.toRingHom = (algebraMap φ.range Ω).comp (φ.rangeRestrict : S →+* φ.range) := by
      ext s; rfl
    rw [h3, ← Polynomial.eval₂_map, hPp]
    exact hpx
  obtain ⟨e, he, he1, hker⟩ := exists_idempotent_tensorMap K φ
  have hey : e * (P.map iR.toRingHom).eval y = 0 := hker _ h1
  set z := e * y
  have hz : ((X * P).map iR.toRingHom).eval z = 0 := by
    rw [Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X, eval_idempotent_mul he, hey,
      zero_add]
    simp only [z]
    have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    linear_combination (y * (P.map iR.toRingHom).coeff 0) * this
  obtain ⟨s, hs⟩ := exists_eq_tmul_one_of_root K z (X * P) (monic_X.mul hPm) hz
  refine ⟨s, ?_⟩
  change φ s = tensorMap K φ y
  rw [← tensorMap_tmul_one K φ s, ← hs]
  simp only [z, map_mul, he1, one_mul]

/-- Nonzero elements of `φ(S)` have their inverse in `φ_K(K ⊗[A] S)`. -/
theorem inv_mem_range_tensorMap (s : S) (hs : φ s ≠ 0) :
    (φ s)⁻¹ ∈ (tensorMap K φ).range := by
  classical
  obtain ⟨hart, hred⟩ := isArtinianRing_tensor (A := A) K (S := S)
  obtain ⟨e, he, he1, hker⟩ := exists_idempotent_tensorMap K φ
  set r : K ⊗[A] S := 1 ⊗ₜ s
  set r' : K ⊗[A] S := e * r + (1 - e)
  have hr' : tensorMap K φ r' = φ s := by
    change tensorMap K φ (e * (1 ⊗ₜ s) + (1 - e)) = φ s
    rw [map_add, map_mul, map_sub, map_one, he1, tensorMap_tmul_one, one_mul, sub_self, add_zero]
  -- `r'` is a unit: all its components in `R ≅ ∏ R/𝔪` are nonzero
  let ε := IsArtinianRing.equivPi (K ⊗[A] S)
  have hunit : IsUnit r' := by
    have : IsUnit (ε r') := by
      rw [Pi.isUnit_iff]
      intro m
      letI := Ideal.Quotient.field m.asIdeal
      rw [IsArtinianRing.equivPi_apply, isUnit_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
      intro hm
      -- either `e ∈ m` (then `1 - e ∉ m` and `e r ∈ m` force `1 - e ∈ m`) or `1 - e ∈ m`
      have hee : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      rcases m.2.isPrime.mem_or_mem (show e * (1 - e) ∈ m.asIdeal by rw [hee]; exact zero_mem _)
        with h | h
      · have : 1 - e ∈ m.asIdeal := by
          have := m.asIdeal.sub_mem hm (m.asIdeal.mul_mem_right r h)
          simpa [r'] using this
        exact m.2.ne_top ((Ideal.eq_top_iff_one _).2 (by
          have := m.asIdeal.add_mem h this; simpa using this))
      · -- `1 - e ∈ m`: then `m` is the kernel component and `r ∉ m`
        have hem : e * r ∈ m.asIdeal := by
          have := m.asIdeal.sub_mem hm h; simpa [r'] using this
        have hrm : r ∈ m.asIdeal := by
          rcases m.2.isPrime.mem_or_mem hem with h' | h'
          · exact absurd (m.asIdeal.add_mem h' h) (by simpa using m.2.ne_top ∘
              (Ideal.eq_top_iff_one _).2)
          · exact h'
        -- `m` contains `1 - e`, hence contains the kernel's complement idempotent; so `m = ker`
        have hkm : ∀ y, tensorMap K φ y = 0 → y ∈ m.asIdeal := fun y hy => by
          have : y = (1 - e) * y := by rw [sub_mul, one_mul, hker y hy, sub_zero]
          rw [this]; exact m.asIdeal.mul_mem_right _ h
        have hle : RingHom.ker (tensorMap K φ).toRingHom ≤ m.asIdeal := fun y hy => hkm y hy
        have : (RingHom.ker (tensorMap K φ).toRingHom).IsPrime := RingHom.ker_isPrime _
        have hkmax : (RingHom.ker (tensorMap K φ).toRingHom).IsMaximal :=
          IsArtinianRing.isMaximal_of_isPrime _
        have heq := hkmax.eq_of_le m.2.ne_top hle
        have : tensorMap K φ r = 0 := by
          have : r ∈ RingHom.ker (tensorMap K φ).toRingHom := heq ▸ hrm
          exact this
        exact hs (by rw [← tensorMap_tmul_one K φ s]; exact this)
    exact (isUnit_map_iff ε r').1 this
  refine ⟨↑hunit.unit⁻¹, ?_⟩
  have h1 : tensorMap K φ (↑hunit.unit⁻¹) * φ s = 1 := by
    rw [← hr', ← map_mul, hunit.val_inv_mul, map_one]
  exact (eq_inv_of_mul_eq_one_left h1)

include K in
/-- **Images of étale algebras over a normal domain in a field are normal.** -/
theorem isIntegrallyClosed_range : IsIntegrallyClosed φ.range := by
  set T := φ.range
  rw [isIntegrallyClosed_iff (FractionRing T)]
  intro w hw
  have hinj : Function.Injective (Algebra.ofId T Ω) := Subtype.val_injective
  let L : FractionRing T →ₐ[T] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId T Ω) hinj
  -- `L w ∈ φ_K(K ⊗[A] S)`
  obtain ⟨n, d, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors T) w
  have hLw : L (IsLocalization.mk' (FractionRing T) n d) = (n : Ω) * ((d : T) : Ω)⁻¹ := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk', div_eq_mul_inv]
    rfl
  obtain ⟨s₁, hs₁⟩ := n.2
  obtain ⟨s₂, hs₂⟩ := (d : T).2
  have hd0 : ((d : T) : Ω) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero d (Subtype.ext h)
  have hF : L (IsLocalization.mk' (FractionRing T) n d) ∈ (tensorMap K φ).range := by
    rw [hLw]
    refine Subalgebra.mul_mem _ ⟨1 ⊗ₜ s₁, by
      change tensorMap K φ (1 ⊗ₜ s₁) = _; rw [tensorMap_tmul_one]; exact hs₁⟩ ?_
    rw [← hs₂] at hd0 ⊢
    exact inv_mem_range_tensorMap K φ s₂ hd0
  have hint : IsIntegral T (L (IsLocalization.mk' (FractionRing T) n d)) := hw.map L
  obtain ⟨s, hs⟩ := mem_range_of_isIntegral K φ _ hF hint
  refine ⟨⟨φ s, s, rfl⟩, ?_⟩
  apply (IsFractionRing.lift hinj).injective
  change L (algebraMap T (FractionRing T) ⟨φ s, s, rfl⟩) = L _
  rw [AlgHom.commutes]
  exact hs

end Field

end StableAdams.HenselianJoin
