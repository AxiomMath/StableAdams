module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.SimpleRing.Principal
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic étaleness of normal curves

Let `A` be an integrally closed domain over `ℂ`, finite over `ℂ[t]` with injective structure map.

* `isEtaleAt_bot`: `A` is étale over `ℂ[t]` at the zero prime. `A_(0) = Frac A` is finite and
  separable over `ℂ(t)` (characteristic zero), and `ℂ(t)` is a localization of `ℂ[t]`.
* `exists_poly_basicOpen_etale`: some nonzero polynomial `P₀` has its basic open `D(P₀) ⊆ Spec A`
  inside the étale locus of `A` over `ℂ[t]` (`Algebra.exists_etale_of_isEtaleAt` and
  `exists_mul_eq_poly`).
* `dvd_gS_pow`: `P₀ ∣ (∏_{s ∈ roots P₀} (t - s))^{deg P₀ + 1}` for nonzero `P₀`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]

/-- **Étale at the generic point.** -/
theorem isEtaleAt_bot (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    Algebra.IsEtaleAt ℂ[X] (⊥ : Ideal A) := by
  have : FaithfulSMul ℂ[X] A := (faithfulSMul_iff_algebraMap_injective ℂ[X] A).2 hinj
  have : Algebra.IsIntegral ℂ[X] A := inferInstance
  let K := FractionRing ℂ[X]
  let L := FractionRing A
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have h1 : Algebra.FormallyEtale ℂ[X] K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℂ[X])
  have h2 : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have h3 : Algebra.FormallyEtale ℂ[X] L := Algebra.FormallyEtale.comp ℂ[X] K L
  have hloc : IsLocalization (⊥ : Ideal A).primeCompl L := by
    rw [Ideal.primeCompl_bot]; infer_instance
  let e : L ≃ₐ[A] Localization.AtPrime (⊥ : Ideal A) :=
    IsLocalization.algEquiv (⊥ : Ideal A).primeCompl L (Localization.AtPrime (⊥ : Ideal A))
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars ℂ[X])

/-- **A nonzero polynomial whose basic open is étale.** -/
theorem exists_poly_basicOpen_etale (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    ∃ P₀ : ℂ[X], P₀ ≠ 0 ∧ (PrimeSpectrum.basicOpen (algebraMap ℂ[X] A P₀) : Set (PrimeSpectrum A)) ⊆
      Algebra.etaleLocus ℂ[X] A := by
  have : Algebra.IsEtaleAt ℂ[X] (⊥ : Ideal A) := isEtaleAt_bot hinj
  have : Algebra.FiniteType ℂ[X] A := inferInstance
  have : Algebra.FinitePresentation ℂ[X] A :=
    (Algebra.FinitePresentation.of_finiteType (R := ℂ[X])).1 inferInstance
  obtain ⟨f, hf, hfet⟩ := Algebra.exists_etale_of_isEtaleAt (R := ℂ[X]) (⊥ : Ideal A)
  have hf0 : f ≠ 0 := fun h => hf (h ▸ (⊥ : Ideal A).zero_mem)
  obtain ⟨b, P₀, hP₀, hfb⟩ := exists_mul_eq_poly hinj hf0 (Algebra.IsIntegral.isIntegral f)
  refine ⟨P₀, hP₀, ?_⟩
  have h1 := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := ℂ[X]) (f := f)).2 hfet
  intro x hx
  apply h1
  rw [← hfb, PrimeSpectrum.basicOpen_mul] at hx
  exact hx.1

/-- `P₀` divides a power of `∏_{s ∈ roots P₀} (t - s)`. -/
theorem dvd_gS_pow {P₀ : ℂ[X]} (hP₀ : P₀ ≠ 0) :
    P₀ ∣ gS P₀.roots.toFinset ^ (P₀.natDegree + 1) := by
  classical
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P₀) IsAlgClosed.card_roots_eq_natDegree
  have hle : P₀.roots ≤ (P₀.natDegree + 1) • P₀.roots.toFinset.val := by
    rw [Multiset.le_iff_count]
    intro s
    rw [Multiset.count_nsmul]
    by_cases hs : s ∈ P₀.roots
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Multiset.mem_toFinset.2 hs), mul_one]
      calc P₀.roots.count s ≤ Multiset.card P₀.roots := Multiset.count_le_card _ _
        _ = P₀.natDegree := IsAlgClosed.card_roots_eq_natDegree
        _ ≤ P₀.natDegree + 1 := Nat.le_succ _
    · rw [Multiset.count_eq_zero_of_notMem hs]; exact Nat.zero_le _
  have hdvd : (P₀.roots.map fun a => X - C a).prod ∣ gS P₀.roots.toFinset ^ (P₀.natDegree + 1) := by
    have h2 : gS P₀.roots.toFinset ^ (P₀.natDegree + 1) =
        (((P₀.natDegree + 1) • P₀.roots.toFinset.val).map fun a => X - C a).prod := by
      rw [Multiset.map_nsmul, Multiset.prod_nsmul, gS, Finset.prod_eq_multiset_prod]
    rw [h2]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)
  have hu : IsUnit (C P₀.leadingCoeff) :=
    isUnit_C.2 (leadingCoeff_ne_zero.2 hP₀).isUnit
  conv_lhs => rw [← hsplit]
  exact hu.mul_left_dvd.2 hdvd

end Artin

end StableAdams.EtaleHomotopyType
