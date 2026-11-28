module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal
public import StableAdams.RingTheory.Etale.FiberCount.DedekindBase
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import StableAdams.RingTheory.Etale.FiberCount.ReducedFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre-count criterion for étaleness over normal bases

Let `A` be an integrally closed domain of finite type over `ℂ`, and `C` a domain finite over `A` with
injective structure map. Write `K = Frac A`, `L = Frac C` and `d = [L : K]`. `A` need not be a
Dedekind domain, and `C` need not be flat.

* `card_fibPt_le_finrank`: every fibre has at most `d` complex points. A separating element `c` has
  minimal polynomial `μ ∈ A[T]` of degree `≤ d`, and its values on the fibre are roots of `μ` at the
  point.
* `exists_etale_away`: if the fibre over `z` has at least `d` complex points, there is `r ∈ A` with
  `z r ≠ 0` and `C[1/r]` étale over `A`. Here `r = Res(μ, μ')` for a separating `c`, and
  `C[1/r] = A[T, 1/r]/μ` is standard étale. The bound `r^d C ⊆ A[c]` comes from the discriminant of the
  power basis `1, c, …, c^{d-1}` of `L/K` (`Algebra.discr_mul_isIntegral_mem_adjoin`).
* **`etale_of_finrank_le_card`**: if every fibre has at least `d` complex points, `C` is étale over `A`.
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

section normal

variable {A C : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [Algebra.FiniteType ℂ A] [CommRing C] [IsDomain C] [Algebra ℂ C] [Algebra A C]
  [IsScalarTower ℂ A C] [Module.Finite A C] [FaithfulSMul A C]

omit [IsDomain A] [IsIntegrallyClosed A] [Algebra.FiniteType ℂ A] [IsDomain C] [Module.Finite A C] [FaithfulSMul A C] in
/-- Values of `c` at fibre points are roots of `minpoly A c` at the base point. -/
lemma eval_minpoly_fibPt (z : AffPt A) (w : FibPt (C := C) z) (c : C) :
    ((minpoly A c).map z.toRingHom).eval (w.1 c) = 0 := by
  have h0 : aeval c (minpoly A c) = 0 := minpoly.aeval A c
  have hw : w.1.toRingHom.comp (algebraMap A C) = z.toRingHom := by
    ext a
    exact congrArg (fun χ : AffPt A => χ a) w.2
  have := congrArg w.1.toRingHom h0
  rw [aeval_def, hom_eval₂, hw, map_zero] at this
  rwa [eval_map]

omit [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra ℂ C] [IsScalarTower ℂ A C] in
/-- The degree of the minimal polynomial over `A` is bounded by `[L : K]`. -/
lemma natDegree_minpoly_le (c : C) :
    (minpoly A c).natDegree ≤ Module.finrank (FractionRing A) (FractionRing C) := by
  have hc : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (FractionRing A) (FractionRing C) hc
  have h2 : ((minpoly A c).map (algebraMap A (FractionRing A))).natDegree = (minpoly A c).natDegree :=
    (minpoly.monic hc).natDegree_map _
  rw [← h2, ← h1]
  exact minpoly.natDegree_le _

omit [IsDomain A] [IsIntegrallyClosed A] [IsDomain C] [FaithfulSMul A C] in
/-- A function on a finite fibre with pairwise distinct values. -/
lemma exists_separating (z : AffPt A) :
    ∃ c : C, Function.Injective fun w : FibPt (C := C) z => w.1 c := by
  classical
  have : Finite (FibPt (C := C) z) := finite_fibPt z
  have : Fintype (FibPt (C := C) z) := Fintype.ofFinite _
  let e := Fintype.equivFin (FibPt (C := C) z)
  obtain ⟨x, hx⟩ := surjective_evFib (C := C) z (fun w => ((e w : ℕ) : ℂ))
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨c, fun w w' h => ?_⟩
  have h1 : ((e w : ℕ) : ℂ) = ((e w' : ℕ) : ℂ) := by
    have h2 := congrFun hx w
    have h3 := congrFun hx w'
    rw [evFib_mk] at h2 h3
    rw [← h2, ← h3]
    exact h
  exact e.injective (Fin.ext (by exact_mod_cast h1))

omit [IsDomain A] [IsIntegrallyClosed A] [IsDomain C] [FaithfulSMul A C] in
/-- The roots of `μ` at `z` contain the values of a separating element on the fibre. -/
lemma card_fibPt_le_card_roots (z : AffPt A) (c : C)
    (hc : Function.Injective fun w : FibPt (C := C) z => w.1 c) :
    Nat.card (FibPt (C := C) z) ≤ ((minpoly A c).map z.toRingHom).roots.toFinset.card := by
  classical
  have : Finite (FibPt (C := C) z) := finite_fibPt z
  have : Fintype (FibPt (C := C) z) := Fintype.ofFinite _
  have hne : (minpoly A c).map z.toRingHom ≠ 0 :=
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := A) c)).map _).ne_zero
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hc]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  exact eval_minpoly_fibPt z w c

/-- **Fibres over a normal base have at most `[L : K]` points.** -/
theorem card_fibPt_le_finrank (z : AffPt A) :
    Nat.card (FibPt (C := C) z) ≤ Module.finrank (FractionRing A) (FractionRing C) := by
  obtain ⟨c, hc⟩ := exists_separating (C := C) z
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := A) c)).natDegree_map z.toRingHom
  calc Nat.card (FibPt (C := C) z) ≤ ((minpoly A c).map z.toRingHom).roots.toFinset.card :=
        card_fibPt_le_card_roots z c hc
    _ ≤ Multiset.card ((minpoly A c).map z.toRingHom).roots := Multiset.toFinset_card_le _
    _ ≤ ((minpoly A c).map z.toRingHom).natDegree := card_roots' _
    _ = (minpoly A c).natDegree := hm
    _ ≤ _ := natDegree_minpoly_le c

/-- At a fibre with at least `[L : K]` points, a separating element has minimal polynomial of degree
`[L : K]`, separable at the base point. -/
lemma natDegree_eq_and_separable (z : AffPt A) (c : C)
    (hc : Function.Injective fun w : FibPt (C := C) z => w.1 c)
    (hd : Module.finrank (FractionRing A) (FractionRing C) ≤ Nat.card (FibPt (C := C) z)) :
    (minpoly A c).natDegree = Module.finrank (FractionRing A) (FractionRing C) ∧
      ((minpoly A c).map z.toRingHom).Separable := by
  have hmon := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := A) c)).map z.toRingHom
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := A) c)).natDegree_map z.toRingHom
  have h1 := card_fibPt_le_card_roots z c hc
  have h2 := Multiset.toFinset_card_le ((minpoly A c).map z.toRingHom).roots
  have h3 := card_roots' ((minpoly A c).map z.toRingHom)
  have h4 := natDegree_minpoly_le (A := A) (C := C) c
  refine ⟨by omega, ?_⟩
  have hsplit : ((minpoly A c).map z.toRingHom).Splits := splits_iff_card_roots.2 (by omega)
  refine (nodup_roots_iff_of_splits hmon.ne_zero hsplit).1 ?_
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 (by omega)

omit [IsIntegrallyClosed A] [Algebra.FiniteType ℂ A] in
/-- The resultant of a monic polynomial and its derivative is nonzero at a point where the
polynomial is separable. -/
lemma resultant_derivative_ne_zero (z : AffPt A) {μ : A[X]} (hμ : μ.Monic)
    (hsep : (μ.map z.toRingHom).Separable) : z (μ.resultant (derivative μ)) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have hm := hμ.natDegree_map z.toRingHom
  have h1 := resultant_map_map (f := μ) (g := derivative μ) (m := μ.natDegree)
    (n := (derivative μ).natDegree) z.toRingHom
  have h2 : (derivative μ).map z.toRingHom = derivative (μ.map z.toRingHom) :=
    (derivative_map μ z.toRingHom).symm
  have h3 : (derivative (μ.map z.toRingHom)).natDegree = (derivative μ).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hm]
  change z.toRingHom _ ≠ 0
  rw [← h1, h2, ← hm, ← h3]
  have hu : IsUnit ((μ.map z.toRingHom).resultant (derivative (μ.map z.toRingHom))) :=
    (isUnit_resultant_iff_isCoprime (hμ.map _)).2 ((separable_def _).1 hsep)
  exact hu.ne_zero

omit [Algebra.FiniteType ℂ A] [Algebra ℂ C] [IsScalarTower ℂ A C] in
/-- **The discriminant bound**: if `c` has minimal polynomial `μ` of degree `[L : K]` and
`μ p + μ' q = r`, then `r^{[L:K]} C ⊆ A[c]`. -/
theorem exists_aeval_eq_pow_mul (c : C)
    (hdeg : (minpoly A c).natDegree = Module.finrank (FractionRing A) (FractionRing C))
    {r : A} {p q : A[X]} (hpq : minpoly A c * p + derivative (minpoly A c) * q = Polynomial.C r)
    (x : C) : ∃ P : A[X],
      aeval c P = algebraMap A C r ^ Module.finrank (FractionRing A) (FractionRing C) * x := by
  classical
  set K := FractionRing A
  set L := FractionRing C
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : Algebra.IsSeparable K L := inferInstance
  set d := Module.finrank K L
  set μ := minpoly A c
  have hcA : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  set c' := algebraMap C L c
  have hcA' : IsIntegral A c' := hcA.map (IsScalarTower.toAlgHom A C L)
  have hcK : IsIntegral K c' := hcA'.tower_top
  have hmin : minpoly K c' = μ.map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K L hcA
  have hdegK : (minpoly K c').natDegree = d := by
    rw [hmin, (minpoly.monic hcA).natDegree_map, hdeg]
  have hadj : Algebra.adjoin K {c'} = ⊤ := by
    refine Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
    rw [Subalgebra.finrank_toSubmodule, (Algebra.adjoin.powerBasis hcK).finrank,
      Algebra.adjoin.powerBasis_dim, hdegK]
  let pb : PowerBasis K L := PowerBasis.ofAdjoinEqTop hcK hadj
  have hgen : pb.gen = c' := rfl
  have hdim : pb.dim = d := by
    rw [PowerBasis.ofAdjoinEqTop_dim]; exact hdegK
  -- the discriminant lies in `A`
  have hdiscr : IsIntegral A (Algebra.discr K pb.basis) := by
    refine Algebra.discr_isIntegral K fun i => ?_
    rw [pb.basis_eq_pow]
    exact hcA'.pow _
  obtain ⟨δ, hδ⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdiscr
  have hx' : IsIntegral A (algebraMap C L x) :=
    (Algebra.IsIntegral.isIntegral (R := A) x).map (IsScalarTower.toAlgHom A C L)
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := A) (K := K) (L := L) (B := pb) hcA' hx'
  -- relation between the discriminant and `r`
  have hμc : aeval c' μ = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hrel : aeval c' (derivative μ) * aeval c' q = algebraMap A L r := by
    have := congrArg (aeval c') hpq
    rw [map_add, map_mul, map_mul, hμc, zero_mul, zero_add, aeval_C] at this
    exact this
  have hder : aeval pb.gen (minpoly K pb.gen).derivative = aeval c' (derivative μ) := by
    rw [hgen, hmin, derivative_map, aeval_map_algebraMap]
  have hq : IsIntegral A (Algebra.norm K (aeval c' q)) := by
    refine Algebra.isIntegral_norm K ?_
    rw [aeval_algebraMap_apply]
    exact (Algebra.IsIntegral.isIntegral (R := A) (aeval c q)).map (IsScalarTower.toAlgHom A C L)
  obtain ⟨ν, hν⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  have hnorm : Algebra.norm K (aeval c' (derivative μ)) * Algebra.norm K (aeval c' q) =
      algebraMap A K r ^ d := by
    rw [← map_mul, hrel, IsScalarTower.algebraMap_apply A K L, Algebra.norm_algebraMap]
  have hdisc := Algebra.discr_powerBasis_eq_norm (pb := pb)
  rw [hder] at hdisc
  set s : A := (-1) ^ (d * (d - 1) / 2)
  have hs : s * s = 1 := by
    simp only [s, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrd : algebraMap A K (r ^ d) = algebraMap A K (s * ν * δ) := by
    rw [map_pow, ← hnorm, map_mul, map_mul, hν, hδ, hdisc]
    have : algebraMap A K s = (-1) ^ (d * (d - 1) / 2) := by simp [s]
    rw [this]
    have hk : ((-1 : K) ^ (d * (d - 1) / 2)) * (-1) ^ (d * (d - 1) / 2) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-(Algebra.norm K (aeval c' (derivative μ)) *
      Algebra.norm K (aeval c' q))) * hk
  have hrd' : r ^ d = s * ν * δ := IsFractionRing.injective A K hrd
  have hmem' : (s * ν) • (Algebra.discr K pb.basis • algebraMap C L x) ∈
      Algebra.adjoin A ({pb.gen} : Set L) := Subalgebra.smul_mem _ hmem _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem'
  obtain ⟨P, hP⟩ := hmem'
  refine ⟨P, IsFractionRing.injective C L ?_⟩
  change aeval pb.gen P = _ at hP
  rw [hgen, aeval_algebraMap_apply] at hP
  rw [hP, ← hδ, map_mul, map_pow, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
    ← IsScalarTower.algebraMap_apply, ← map_mul, ← IsScalarTower.algebraMap_apply A C L,
    ← map_pow, hrd', mul_assoc]

omit [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra ℂ C] [IsScalarTower ℂ A C] in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`C[1/r]` is standard étale** when `μ p + μ' q = r ≠ 0` and `r^N C ⊆ A[c]`. -/
theorem etale_away_of_bound (c : C) {r : A} (hr : r ≠ 0) {p q : A[X]}
    (hpq : minpoly A c * p + derivative (minpoly A c) * q = Polynomial.C r) (N : ℕ)
    (hb : ∀ x : C, ∃ P : A[X], aeval c P = algebraMap A C r ^ N * x) :
    Algebra.Etale A (Localization.Away (algebraMap A C r)) := by
  classical
  set μ := minpoly A c
  have hcA : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  have hμ : μ.Monic := minpoly.monic hcA
  have : Module.IsTorsionFree A C :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective A C)
  set Cr := Localization.Away (algebraMap A C r)
  have hr' : algebraMap A C r ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap A C)]; exact fun h => hr (FaithfulSMul.algebraMap_injective A C h)
  have hCr : Function.Injective (algebraMap C Cr) :=
    IsLocalization.injective Cr (powers_le_nonZeroDivisors_of_noZeroDivisors hr')
  let P : StandardEtalePair A := ⟨μ, hμ, Polynomial.C r, q, p, 1, by rw [pow_one]; linear_combination hpq⟩
  let φ : AdjoinRoot μ →ₐ[A] C := AdjoinRoot.liftAlgHom μ (Algebra.ofId A C) c (minpoly.aeval A c)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    have hf : aeval c f = 0 := by
      rw [← hy]; rfl
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hcA hf)
  let _ : Algebra (AdjoinRoot μ) Cr := ((algebraMap C Cr).comp φ.toRingHom).toAlgebra
  have hsc : IsScalarTower A (AdjoinRoot μ) Cr := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A Cr a = algebraMap C Cr (φ (algebraMap A (AdjoinRoot μ) a))
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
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
  let e : Localization.Away (AdjoinRoot.mk μ (Polynomial.C r)) ≃ₐ[A] Cr :=
    (IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk μ (Polynomial.C r)))
      (Localization.Away (AdjoinRoot.mk μ (Polynomial.C r))) Cr).restrictScalars A
  have : Algebra.IsStandardEtale A Cr :=
    Algebra.IsStandardEtale.of_equiv (P.equivAwayAdjoinRoot.trans e)
  infer_instance

/-- **Local étaleness at a fibre with enough points.** -/
theorem exists_etale_away (z : AffPt A)
    (hd : Module.finrank (FractionRing A) (FractionRing C) ≤ Nat.card (FibPt (C := C) z)) :
    ∃ r : A, z r ≠ 0 ∧ Algebra.Etale A (Localization.Away (algebraMap A C r)) := by
  obtain ⟨c, hc⟩ := exists_separating (C := C) z
  obtain ⟨hdeg, hsep⟩ := natDegree_eq_and_separable z c hc hd
  have hμ : (minpoly A c).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral c)
  have hpos : 0 < Module.finrank (FractionRing A) (FractionRing C) := Module.finrank_pos
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (minpoly A c)
    (derivative (minpoly A c)) le_rfl le_rfl (Or.inl (by omega))
  set r := (minpoly A c).resultant (derivative (minpoly A c))
  have hz : z r ≠ 0 := resultant_derivative_ne_zero z hμ hsep
  have hr : r ≠ 0 := fun h => hz (by rw [h, map_zero])
  exact ⟨r, hz, etale_away_of_bound c hr hpq _ (exists_aeval_eq_pow_mul c hdeg hpq)⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **The fibre-count criterion over normal bases**: if every fibre has at least `[L : K]` complex
points, then `C` is étale over `A`. -/
theorem etale_of_finrank_le_card
    (h : ∀ z : AffPt A, Module.finrank (FractionRing A) (FractionRing C) ≤ Nat.card (FibPt (C := C) z)) :
    Algebra.Etale A C := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FiniteType ℂ C := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FinitePresentation A C :=
    (Algebra.FinitePresentation.of_finiteType (R := A)).1 inferInstance
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  by_contra hne
  have hK : IsClosed (Algebra.etaleLocus A C)ᶜ := Algebra.isOpen_etaleLocus.isClosed_compl
  obtain ⟨q, hq⟩ : ((Algebra.etaleLocus A C)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]; exact hne
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.2.ne_top
  let M' : PrimeSpectrum C := ⟨M, hM.isPrime⟩
  have hM' : M' ∈ (Algebra.etaleLocus A C)ᶜ := by
    have hcl : M' ∈ closure {q} := (PrimeSpectrum.le_iff_mem_closure q M').1 hqM
    exact closure_minimal (Set.singleton_subset_iff.2 hq) hK hcl
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq M
  obtain ⟨r, hr, het⟩ := exists_etale_away (C := C) (AffPt.comap (φAC A C) χ) (h _)
  have hsub := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := A) (f := algebraMap A C r)).2 het
  apply hM'
  apply hsub
  change algebraMap A C r ∉ M
  rw [← hχ, RingHom.mem_ker]
  exact hr

end normal

end Artin

end StableAdams.EtaleHomotopyType
