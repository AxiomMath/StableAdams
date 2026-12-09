module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CoverModelEtale
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.GenericEtale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nonvanishing loci are dense on normal curves

* **`dense_ne_zero_normalCurve`**: let `A` be an integrally closed domain, finite over `ℂ[t]` with
  injective structure map, and `a ∈ A` nonzero. Then `{χ | χ a ≠ 0}` is dense in `AffPt A`.

  `a` divides a nonzero polynomial `Q`. With `P₀` from generic étaleness (`exists_poly_basicOpen_etale`),
  take `S` the roots of `P₀ Q` and `R = A[1/∏_{s ∈ S}(t - s)]`, which is finite étale over `AS S`.
  Then `Z° = {t ∉ S}` is dense (`curve_analytic_props`) and contained in `{a ≠ 0}`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Nonvanishing loci are dense on normal curves.** -/
theorem dense_ne_zero_normalCurve [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap ℂ[X] A)) {a : A} (ha : a ≠ 0) :
    Dense {χ : AffPt A | χ a ≠ 0} := by
  classical
  obtain ⟨P₁, hP₁, hét⟩ := exists_poly_basicOpen_etale hinj
  obtain ⟨b, Q, hQ, hab⟩ := exists_mul_eq_poly hinj ha (Algebra.IsIntegral.isIntegral a)
  set P₀ := P₁ * Q
  have hP₀ : P₀ ≠ 0 := mul_ne_zero hP₁ hQ
  have hét' : (PrimeSpectrum.basicOpen (algebraMap ℂ[X] A P₀) : Set (PrimeSpectrum A)) ⊆
      Algebra.etaleLocus ℂ[X] A := by
    intro p hp
    apply hét
    rw [map_mul, PrimeSpectrum.basicOpen_mul] at hp
    exact hp.1
  set S := P₀.roots.toFinset
  set g := gS S
  let R := Localization.Away (algebraMap ℂ[X] A g)
  let algAS : Algebra (AS S) R :=
    (IsLocalization.Away.map (AS S) R (algebraMap ℂ[X] A) g).toAlgebra
  have hmap : ∀ f : ℂ[X], algebraMap (AS S) R (algebraMap ℂ[X] (AS S) f) = algebraMap ℂ[X] R f := by
    intro f
    change IsLocalization.Away.map (AS S) R (algebraMap ℂ[X] A) g (algebraMap ℂ[X] (AS S) f) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply ℂ[X] A R]
  have t1 : IsScalarTower ℂ[X] (AS S) R := IsScalarTower.of_algebraMap_eq fun f => (hmap f).symm
  have t2 : IsScalarTower ℂ (AS S) R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (AS S), hmap, ← IsScalarTower.algebraMap_apply]
  have hpow : Algebra.algebraMapSubmonoid A (Submonoid.powers g) =
      Submonoid.powers (algebraMap ℂ[X] A g) := Submonoid.map_powers _ _
  have hlocR : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers g)) R := by
    rw [hpow]; infer_instance
  have hfin : Module.Finite (AS S) R :=
    Module.Finite.of_isLocalization ℂ[X] A (Submonoid.powers g)
  have hfe : Algebra.FormallyEtale ℂ[X] R := by
    refine (Algebra.basicOpen_subset_etaleLocus_iff (R := ℂ[X]) (f := algebraMap ℂ[X] A g)).1 ?_
    refine subset_trans (fun p hp => ?_) hét'
    obtain ⟨q, hq⟩ := dvd_gS_pow hP₀
    simp only [PrimeSpectrum.basicOpen] at hp ⊢
    intro hP
    apply hp
    have : algebraMap ℂ[X] A g ^ (P₀.natDegree + 1) ∈ p.asIdeal := by
      rw [← map_pow, hq, map_mul]; exact p.asIdeal.mul_mem_right _ hP
    exact p.2.mem_of_pow_mem _ this
  have hfe' : Algebra.FormallyEtale (AS S) R := by
    have : IsLocalization ((Submonoid.powers g).map (algebraMap ℂ[X] A)) R := by
      rw [← Algebra.algebraMapSubmonoid]; exact hlocR
    exact Algebra.FormallyEtale.localization_base (Submonoid.powers g) (Rₘ := AS S) (Sₘ := R)
  have hfp : Algebra.FinitePresentation (AS S) R :=
    (Algebra.FinitePresentation.of_finiteType (R := AS S)).1 inferInstance
  have het : Algebra.Etale (AS S) R := ⟨hfe', hfp⟩
  obtain ⟨-, -, -, -, hZd, -, -⟩ := curve_analytic_props (S := S) (R := R) hinj
  refine hZd.mono fun χ hχ => ?_
  have hχ' : tA A χ ∉ (↑S : Set ℂ) := hχ
  intro h0
  have hQχ : χ (algebraMap ℂ[X] A Q) = Q.eval (tA A χ) := eval_algebraMap_A χ Q
  have h1 : Q.eval (tA A χ) = 0 := by
    rw [← hQχ, ← hab, map_mul, h0, zero_mul]
  apply hχ'
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP₀, IsRoot.def, eval_mul, h1, mul_zero]

end Artin

end StableAdams.EtaleHomotopyType
