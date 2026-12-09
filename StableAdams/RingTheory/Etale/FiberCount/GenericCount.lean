module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import StableAdams.RingTheory.Etale.FiberCount.DedekindBase
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Etale.FiberCount.ReducedFiber
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic fibre counts of finite domains over normal bases

Let `A` be an integrally closed domain of finite type over `ℂ` and `C` a domain, finite over `A`
with `FaithfulSMul A C`. Write `d = [Frac C : Frac A]`.

* `exists_primitive`: some `c ∈ C` has minimal polynomial over `A` of degree `d`.
* `exists_fibPt_of_root`: let `μ p + μ' q = r`, where `μ` is the minimal polynomial of such a `c`.
  If `z r ≠ 0` and `t` is a root of `μ` at `z`, then there is a complex point of `C` over `z` with
  `c ↦ t`. It is obtained by lifting through `C[1/r] = (A[T]/μ)[1/r]`.
* **`exists_generic_card`**: there is a nonzero `r ∈ A` such that every fibre over `{z r ≠ 0}` has
  exactly `d` complex points.
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

variable {A C : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [Algebra.FiniteType ℂ A] [CommRing C] [IsDomain C] [Algebra ℂ C] [Algebra A C]
  [IsScalarTower ℂ A C] [Module.Finite A C] [FaithfulSMul A C]

omit [Algebra.FiniteType ℂ A] [Algebra ℂ C] [IsScalarTower ℂ A C] in
/-- **A primitive element in `C`.** -/
theorem exists_primitive :
    ∃ c : C, (minpoly A c).natDegree = Module.finrank (FractionRing A) (FractionRing C) := by
  classical
  set K := FractionRing A
  set L := FractionRing C
  have : CharZero K := charZero_of_injective_algebraMap
    ((algebraMap A K).comp (algebraMap ℂ A)).injective
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := C) α
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  obtain ⟨b, a, ha, hab⟩ := exists_mul_eq_base hy0 (Algebra.IsIntegral.isIntegral (R := A) y)
  refine ⟨x * b, ?_⟩
  have hcA : IsIntegral A (x * b) := Algebra.IsIntegral.isIntegral _
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions K L hcA
  rw [← (minpoly.monic hcA).natDegree_map (algebraMap A K), ← hmin]
  have hcK : IsIntegral K (algebraMap C L (x * b)) := (hcA.map (IsScalarTower.toAlgHom A C L)).tower_top
  rw [← IntermediateField.adjoin.finrank hcK]
  have haK : algebraMap A K a ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap A K)]
    exact fun h => ha (IsFractionRing.injective A K h)
  have hyL : algebraMap C L y ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap C L)]
    exact fun h => hy0 (IsFractionRing.injective C L h)
  have haL : algebraMap K L (algebraMap A K a) ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap K L)]
    exact fun h => haK ((algebraMap K L).injective h)
  have heq : algebraMap C L x / algebraMap C L y =
      algebraMap C L (x * b) * (algebraMap K L (algebraMap A K a))⁻¹ := by
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A C L, ← hab,
      map_mul, map_mul]
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A C L, ← hab,
      map_mul] at haL
    have hbL : algebraMap C L b ≠ 0 := right_ne_zero_of_mul haL
    have h1 : algebraMap C L b * (algebraMap C L b)⁻¹ = 1 := mul_inv_cancel₀ hbL
    calc algebraMap C L x / algebraMap C L y
        = algebraMap C L x * (algebraMap C L y)⁻¹ * (algebraMap C L b * (algebraMap C L b)⁻¹) := by
          rw [h1, mul_one, div_eq_mul_inv]
      _ = _ := by rw [mul_inv]; ring
  have htop : IntermediateField.adjoin K {algebraMap C L (x * b)} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff, heq]
    refine mul_mem (IntermediateField.mem_adjoin_simple_self K _) ?_
    rw [← map_inv₀]
    exact IntermediateField.algebraMap_mem _ _
  rw [htop, IntermediateField.finrank_top']

omit [IsIntegrallyClosed A] [Algebra.FiniteType ℂ A] [IsDomain C] [Algebra ℂ C]
  [IsScalarTower ℂ A C] [Module.Finite A C] [FaithfulSMul A C] in
/-- The resultant of a monic polynomial and its derivative, at a point. -/
lemma map_resultant_derivative (z : AffPt A) {μ : A[X]} (hμ : μ.Monic) :
    z (μ.resultant (derivative μ)) =
      (μ.map z.toRingHom).resultant (derivative (μ.map z.toRingHom)) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have hm := hμ.natDegree_map z.toRingHom
  have h1 := resultant_map_map (f := μ) (g := derivative μ) (m := μ.natDegree)
    (n := (derivative μ).natDegree) z.toRingHom
  have h2 : (derivative μ).map z.toRingHom = derivative (μ.map z.toRingHom) :=
    (derivative_map μ z.toRingHom).symm
  have h3 : (derivative (μ.map z.toRingHom)).natDegree = (derivative μ).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hm]
  change z.toRingHom _ = _
  rw [← h1, h2, ← hm, ← h3]

omit [Algebra.FiniteType ℂ A] [Algebra ℂ C] [IsScalarTower ℂ A C] in
/-- **The resultant of a minimal polynomial and its derivative is nonzero** (characteristic zero). -/
theorem resultant_ne_zero_of_primitive (c : C) :
    (minpoly A c).resultant (derivative (minpoly A c)) ≠ 0 := by
  set K := FractionRing A
  set L := FractionRing C
  have : CharZero K := charZero_of_injective_algebraMap
    ((algebraMap A K).comp (algebraMap ℂ A)).injective
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have hcA : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  have hμ : (minpoly A c).Monic := minpoly.monic hcA
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions K L hcA
  have hsep : (minpoly K (algebraMap C L c)).Separable := Algebra.IsSeparable.isSeparable K _
  rw [hmin] at hsep
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have h1 := resultant_map_map (f := minpoly A c) (g := derivative (minpoly A c))
    (m := (minpoly A c).natDegree) (n := (derivative (minpoly A c)).natDegree) (algebraMap A K)
  have h2 : (derivative (minpoly A c)).map (algebraMap A K) =
      derivative ((minpoly A c).map (algebraMap A K)) := (derivative_map _ _).symm
  have h3 : (derivative ((minpoly A c).map (algebraMap A K))).natDegree =
      (derivative (minpoly A c)).natDegree := by
    rw [← h2, natDegree_map_eq_of_injective hinj]
  have h4 := hμ.natDegree_map (algebraMap A K)
  have key : ((minpoly A c).map (algebraMap A K)).resultant
      (derivative ((minpoly A c).map (algebraMap A K))) =
      algebraMap A K ((minpoly A c).resultant (derivative (minpoly A c))) := by
    rw [← h1, h2, h4, h3]
  intro h0
  rw [h0, map_zero] at key
  exact resultant_ne_zero _ _ ((separable_def _).1 hsep) key

omit [Algebra.FiniteType ℂ A] in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Points over a root.** -/
theorem exists_fibPt_of_root (c : C) {r : A} (hr : r ≠ 0) (N : ℕ)
    (hb : ∀ x : C, ∃ P : A[X], aeval c P = algebraMap A C r ^ N * x) (z : AffPt A) (hz : z r ≠ 0)
    {t : ℂ} (ht : ((minpoly A c).map z.toRingHom).eval t = 0) :
    ∃ w : FibPt (C := C) z, w.1 c = t := by
  classical
  set μ := minpoly A c
  have hcA : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  have : Module.IsTorsionFree A C :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective A C)
  set Cr := Localization.Away (algebraMap A C r)
  have hr' : algebraMap A C r ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap A C)]; exact fun h => hr (FaithfulSMul.algebraMap_injective A C h)
  have hCr : Function.Injective (algebraMap C Cr) :=
    IsLocalization.injective Cr (powers_le_nonZeroDivisors_of_noZeroDivisors hr')
  let φ : AdjoinRoot μ →ₐ[A] C := AdjoinRoot.liftAlgHom μ (Algebra.ofId A C) c (minpoly.aeval A c)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    have hf : aeval c f = 0 := by rw [← hy]; rfl
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hcA hf)
  let _ : Algebra (AdjoinRoot μ) Cr := ((algebraMap C Cr).comp φ.toRingHom).toAlgebra
  have hφr : φ (AdjoinRoot.mk μ (Polynomial.C r)) = algebraMap A C r := by
    rw [AdjoinRoot.mk_C]; exact φ.commutes r
  have hloc : IsLocalization.Away (AdjoinRoot.mk μ (Polynomial.C r)) Cr := by
    refine ⟨fun y => ?_, fun z => ?_, fun {a b} h => ?_⟩
    · obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      change IsUnit (algebraMap C Cr (φ (AdjoinRoot.mk μ (Polynomial.C r))) ^ n)
      rw [hφr]
      exact (IsLocalization.Away.algebraMap_isUnit (algebraMap A C r)).pow n
    · obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A C r)) z
      obtain ⟨n, hn⟩ := s.2
      obtain ⟨Q, hQ⟩ := hb x
      refine ⟨⟨AdjoinRoot.mk μ Q, ⟨AdjoinRoot.mk μ (Polynomial.C r) ^ (n + N), n + N, rfl⟩⟩, ?_⟩
      change IsLocalization.mk' Cr x s * algebraMap C Cr (φ (AdjoinRoot.mk μ (Polynomial.C r) ^ (n + N))) =
        algebraMap C Cr (φ (AdjoinRoot.mk μ Q))
      have hQ' : φ (AdjoinRoot.mk μ Q) = aeval c Q := rfl
      have hn' : algebraMap A C r ^ n = (s : C) := hn
      rw [map_pow, hφr, hQ', hQ, pow_add, map_mul, ← mul_assoc, hn', IsLocalization.mk'_spec,
        map_mul, mul_comm]
    · have h' : a = b := hφ (hCr h)
      exact ⟨1, by rw [h']⟩
  -- the point of `A[T]/μ` at `t`
  have hroot : μ.eval₂ z.toRingHom t = 0 := by rw [← eval_map]; exact ht
  let χ : AdjoinRoot μ →+* ℂ := AdjoinRoot.lift z.toRingHom t hroot
  have hχr : IsUnit (χ (AdjoinRoot.mk μ (Polynomial.C r))) := by
    rw [AdjoinRoot.mk_C, AdjoinRoot.lift_of]; exact Ne.isUnit hz
  let ψ : Cr →+* ℂ := IsLocalization.Away.lift (AdjoinRoot.mk μ (Polynomial.C r)) hχr
  have hψ : ∀ y : AdjoinRoot μ, ψ (algebraMap C Cr (φ y)) = χ y := fun y =>
    IsLocalization.Away.lift_eq (AdjoinRoot.mk μ (Polynomial.C r)) hχr y
  have hψA : ∀ a : A, ψ (algebraMap C Cr (algebraMap A C a)) = z a := by
    intro a
    have := hψ (AdjoinRoot.of μ a)
    rw [show φ (AdjoinRoot.of μ a) = algebraMap A C a from φ.commutes a, AdjoinRoot.lift_of] at this
    exact this
  let w : AffPt C :=
    { toRingHom := ψ.comp (algebraMap C Cr)
      commutes' := fun c' => by
        change ψ (algebraMap C Cr (algebraMap ℂ C c')) = c'
        rw [IsScalarTower.algebraMap_apply ℂ A C, hψA, AlgHom.commutes, Algebra.algebraMap_self_apply] }
  have hw : AffPt.comap (φAC A C) w = z := by
    ext a
    exact hψA a
  refine ⟨⟨w, hw⟩, ?_⟩
  change ψ (algebraMap C Cr c) = t
  have := hψ (AdjoinRoot.root μ)
  rw [show φ (AdjoinRoot.root μ) = c from AdjoinRoot.liftAlgHom_root _ _ _ _, AdjoinRoot.lift_root] at this
  exact this

set_option synthInstance.maxHeartbeats 400000 in
/-- **Generic fibre counts.** -/
theorem exists_generic_card :
    ∃ r : A, r ≠ 0 ∧ ∀ z : AffPt A, z r ≠ 0 →
      Nat.card (FibPt (C := C) z) = Module.finrank (FractionRing A) (FractionRing C) := by
  classical
  obtain ⟨c, hdeg⟩ := exists_primitive (A := A) (C := C)
  set μ := minpoly A c
  have hμ : μ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral c)
  have hpos : 0 < Module.finrank (FractionRing A) (FractionRing C) := Module.finrank_pos
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant μ (derivative μ) le_rfl le_rfl
    (Or.inl (by omega))
  set r := μ.resultant (derivative μ)
  have hr : r ≠ 0 := resultant_ne_zero_of_primitive c
  refine ⟨r, hr, fun z hz => le_antisymm (card_fibPt_le_finrank z) ?_⟩
  have hsep : (μ.map z.toRingHom).Separable := by
    rw [separable_def, ← isUnit_resultant_iff_isCoprime (hμ.map _), ← map_resultant_derivative z hμ]
    exact Ne.isUnit hz
  have hb := exists_aeval_eq_pow_mul c hdeg hpq
  have hm : (μ.map z.toRingHom).natDegree = μ.natDegree := hμ.natDegree_map _
  have hsplit : (μ.map z.toRingHom).Splits := IsAlgClosed.splits _
  have hcard : (μ.map z.toRingHom).roots.toFinset.card = μ.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), splits_iff_card_roots.1 hsplit, hm]
  have : Finite (FibPt (C := C) z) := finite_fibPt z
  have : Fintype (FibPt (C := C) z) := Fintype.ofFinite _
  choose w hw using fun t : (μ.map z.toRingHom).roots.toFinset =>
    exists_fibPt_of_root c hr _ hb z hz (t := t.1) (by
      have := t.2
      rw [Multiset.mem_toFinset, mem_roots (hμ.map _).ne_zero, IsRoot.def] at this
      exact this)
  have hinj : Function.Injective w := fun t₁ t₂ h => Subtype.ext (by
    rw [← hw t₁, ← hw t₂, h])
  rw [← hdeg, ← hcard, ← Fintype.card_coe, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective w hinj

end Artin

end StableAdams.EtaleHomotopyType
