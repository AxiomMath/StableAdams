module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.Normalization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteSurjectiveDescent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.ZariskiGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduction of Riemann existence to normal domains

* `isLocalization_away_eval`: for a finite product `∏ Bᵢ`, the projection to `Bᵢ` is the localization
  away from the idempotent `Pi.single i 1`.
* **`riemannExistenceAffine_piProd`**: Riemann existence for `Spec (∏ Bᵢ)` (`ι` finite) follows from
  Riemann existence for every `Spec Bᵢ`. The proof is Zariski gluing along the open immersions
  `Spec Bᵢ ↪ Spec (∏ Bⱼ)`.
* **`riemannExistenceAffine_of_normal`**: for `Z` affine of finite type over `ℂ` (arbitrary: possibly
  nonreduced, reducible, disconnected or empty), Riemann existence for `Z` follows from Riemann existence
  for `Spec` of each normalization factor `(Γ(Z) ⧸ 𝔭)~`, `𝔭` minimal, each an integrally closed
  domain. The proof is descent along the finite surjective normalization `normπ Z`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

section pi

variable {ι : Type} (B : ι → Type) [∀ i, CommRing (B i)]

/-- The evaluation algebra structure on a factor of a product. -/
abbrev evalAlg [DecidableEq ι] (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra

/-- **A factor of a product is a localization away from its idempotent.** -/
theorem isLocalization_away_eval [DecidableEq ι] (i : ι) :
    letI := evalAlg B i
    IsLocalization.Away (Pi.single i 1 : ∀ j, B j) (B i) := by
  letI := evalAlg B i
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · obtain ⟨n, hn⟩ := y.2
    rw [← hn]
    change IsUnit ((Pi.evalRingHom B i) ((Pi.single i 1 : ∀ j, B j) ^ n))
    simp
  · refine ⟨(Pi.single i z, 1), ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · refine ⟨⟨Pi.single i 1, 1, pow_one _⟩, ?_⟩
    change (Pi.evalRingHom B i) x = (Pi.evalRingHom B i) y at h
    simp only [Pi.evalRingHom_apply] at h
    funext j
    simp only [Pi.mul_apply]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [Pi.single_eq_of_ne hj]

end pi

section piRE

variable {ι : Type} [Finite ι] (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]

lemma isOpenImmersion_specHom_eval [DecidableEq ι] (i : ι) :
    IsOpenImmersion (specHom (Pi.evalAlgHom ℂ B i)).left := by
  letI := evalAlg B i
  haveI := isLocalization_away_eval B i
  exact IsOpenImmersion.of_isLocalization (Pi.single i 1 : ∀ j, B j)

lemma exists_specHom_eval_apply [DecidableEq ι] (z : (specOver (∀ i, B i)).left) :
    ∃ i, ∃ w : (specOver (B i)).left, (specHom (Pi.evalAlgHom ℂ B i)).left w = z := by
  have : Fintype ι := Fintype.ofFinite ι
  have hnot : ∃ i, (Pi.single i 1 : ∀ j, B j) ∉ (z : PrimeSpectrum (∀ j, B j)).asIdeal := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ∀ j, B j) ∈ (z : PrimeSpectrum (∀ j, B j)).asIdeal := by
      rw [← Finset.univ_sum_single (1 : ∀ j, B j)]
      exact Ideal.sum_mem _ fun i _ => hall i
    exact (z : PrimeSpectrum (∀ j, B j)).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨i, hi⟩ := hnot
  letI := evalAlg B i
  haveI := isLocalization_away_eval B i
  have hr := PrimeSpectrum.localization_away_comap_range (B i) (Pi.single i 1 : ∀ j, B j)
  have hz : (z : PrimeSpectrum (∀ j, B j)) ∈ Set.range (PrimeSpectrum.comap (algebraMap (∀ j, B j) (B i))) := by
    rw [hr]; exact hi
  obtain ⟨w, hw⟩ := hz
  exact ⟨i, w, hw⟩

/-- **Riemann existence for `Spec` of a finite product** from its factors. -/
theorem riemannExistenceAffine_piProd [LocallyOfFiniteType (specOver (∀ i, B i)).hom]
    (h : ∀ i, RiemannExistenceAffine (specOver (B i))) :
    RiemannExistenceAffine (specOver (∀ i, B i)) := by
  classical
  exact riemannExistenceAffine_of_openImmersions (specOver (∀ i, B i)) ι (fun i => specOver (B i))
    (fun i => specHom (Pi.evalAlgHom ℂ B i)) (fun i => isOpenImmersion_specHom_eval B i)
    (fun i => inferInstance) (fun z => exists_specHom_eval_apply B z) h

end piRE

section normal

variable (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]

instance : Algebra.FiniteType ℂ (secRing Z) := finiteType_chart Z.hom (isAffineOpen_top _)

instance : IsNoetherianRing (secRing Z) := Algebra.FiniteType.isNoetherianRing ℂ (secRing Z)

instance : Finite (minimalPrimes (secRing Z)) :=
  (minimalPrimes.finite_of_isNoetherianRing (R := secRing Z)).to_subtype

lemma lft_normOver : LocallyOfFiniteType (normOver Z).hom := by
  have : Module.Finite (secRing Z) (normRing Z) := finite_normAlg ℂ (secRing Z)
  have : Algebra.FiniteType ℂ (normRing Z) := Algebra.FiniteType.trans (S := secRing Z) inferInstance
    inferInstance
  change LocallyOfFiniteType (specStr (normRing Z))
  exact HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)

/-- **Reduction of Riemann existence to normal domains**: for `Z` affine of finite type over `ℂ`,
Riemann existence for every normalization factor `Spec (Γ(Z) ⧸ 𝔭)~` (`𝔭` minimal; each factor an
integrally closed domain, `isIntegrallyClosed_normComp`) implies Riemann existence for `Z`. -/
theorem riemannExistenceAffine_of_normal
    (hN : ∀ p : minimalPrimes (secRing Z), RiemannExistenceAffine (specOver (compNorm (secRing Z) p))) :
    RiemannExistenceAffine Z := by
  have := lft_normOver Z
  exact riemannExistenceAffine_of_finiteSurjective (normπ Z) (riemannExistenceAffine_piProd _ hN)

end normal

end Artin

end StableAdams.EtaleHomotopyType
