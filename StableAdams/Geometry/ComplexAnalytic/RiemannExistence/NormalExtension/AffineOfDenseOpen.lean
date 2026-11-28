module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TotallySplit
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ArbitraryCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ConnectedCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.OfCoverModel
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NormalDomain
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence for all affine schemes, from the two analytic cores

* **`DenseOpenRE`**: Riemann existence holds for a cofinal family of complements of hypersurfaces in
  `𝔸ⁿ`. For every `n` and every nonzero `Δ ∈ ℂ[x₁, …, xₙ]`, some nonzero multiple `Δ'` of `Δ` has
  `RiemannExistenceAffine (specOver ℂ[x][1/Δ'])`. This is a stated predicate, the algebraization
  core (I), and is not proved here.
* **`riemannExistenceAffine_specOver_normal`**: under `NormalUnibranch` and `DenseOpenRE`, every
  integrally closed domain `B` of finite type over `ℂ`, of any dimension, satisfies
  `RiemannExistenceAffine (specOver B)`. The proof takes a Noether normalization `P → B` and generic
  étaleness (`exists_etale_away_base`), giving `Δ`. `DenseOpenRE` supplies `Δ'`. Then
  `P[1/Δ'] → B[1/Δ']` is finite étale surjective, so RE ascends and extends to `B`
  (`riemannExistenceAffine_specOver_of_basicOpen`).
* **`riemannExistenceAffine_of_cores`**: under the same two premises, RE holds for every affine `Z`
  locally of finite type over `ℂ` (normalization reduction). `Z` may be singular, nonreduced,
  reducible, disconnected or empty.

The two premises are explicit hypotheses.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Riemann existence from a basic open** (normal bases). -/
theorem riemannExistenceAffine_specOver_of_basicOpen (hUB : NormalUnibranch) (B : Type)
    [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B] [Algebra.FiniteType ℂ B]
    {h : B} (hh : h ≠ 0) (hRE : RiemannExistenceAffine (specOver (Localization.Away h))) :
    RiemannExistenceAffine (specOver B) :=
  riemannExistenceAffine_of_coverModel B fun E _ fA hcov hfin hne =>
    coverModel_normal hUB B hh hRE E fA hcov hfin hne

/-- **Riemann existence for a cofinal family of hypersurface complements** (the stated core (I)). -/
def DenseOpenRE : Prop :=
  ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), Δ ≠ 0 → ∃ Δ' : MvPolynomial (Fin n) ℂ, Δ' ≠ 0 ∧ Δ ∣ Δ' ∧
    RiemannExistenceAffine (specOver (Localization.Away Δ'))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Riemann existence for normal domains of any dimension**, from the two cores. -/
theorem riemannExistenceAffine_specOver_normal (hUB : NormalUnibranch) (hD : DenseOpenRE)
    (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B]
    [Algebra.FiniteType ℂ B] : RiemannExistenceAffine (specOver B) := by
  classical
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  let P := MvPolynomial (Fin s) ℂ
  let _ : Algebra P B := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.Finite P B := hgfin
  obtain ⟨Δ, hΔ, hét⟩ := exists_etale_away_base (R := P) (A := B) hginj
  obtain ⟨Δ', hΔ', hdvd, hRE'⟩ := hD s Δ hΔ
  set h := algebraMap P B Δ'
  have hh : h ≠ 0 := fun h0 => hΔ' (hginj (h0.trans (map_zero _).symm))
  -- `B[1/Δ']` is étale over `P`
  have : Algebra.FinitePresentation P B :=
    (Algebra.FinitePresentation.of_finiteType (R := P)).1 inferInstance
  have hsub : (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum B)) ⊆ Algebra.etaleLocus P B := by
    have h1 := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := P) (f := algebraMap P B Δ)).2 hét
    refine subset_trans (fun q hq => ?_) h1
    obtain ⟨c, hc⟩ := hdvd
    simp only [PrimeSpectrum.basicOpen, SetLike.mem_coe] at hq ⊢
    intro hmem
    apply hq
    change algebraMap P B Δ' ∈ q.asIdeal
    rw [hc, map_mul]
    exact q.asIdeal.mul_mem_right _ hmem
  have hétB : Algebra.Etale P (Localization.Away h) :=
    (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := P) (f := h)).1 hsub
  -- `P[1/Δ'] → B[1/Δ']`
  let PΔ := Localization.Away Δ'
  let Bh := Localization.Away h
  let _ : Algebra PΔ Bh := (IsLocalization.Away.map PΔ Bh (algebraMap P B) Δ').toAlgebra
  have hmap : ∀ f : P, algebraMap PΔ Bh (algebraMap P PΔ f) = algebraMap P Bh f := by
    intro f
    change IsLocalization.Away.map PΔ Bh (algebraMap P B) Δ' (algebraMap P PΔ f) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply P B Bh]
  have t1 : IsScalarTower P PΔ Bh := IsScalarTower.of_algebraMap_eq fun f => (hmap f).symm
  have t2 : IsScalarTower ℂ PΔ Bh := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ P PΔ, hmap, ← IsScalarTower.algebraMap_apply]
  have hpow : Algebra.algebraMapSubmonoid B (Submonoid.powers Δ') = Submonoid.powers h :=
    Submonoid.map_powers _ _
  have hlocB : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers Δ')) Bh := by
    rw [hpow]; infer_instance
  have hfinB : Module.Finite PΔ Bh := Module.Finite.of_isLocalization P B (Submonoid.powers Δ')
  have hfe : Algebra.FormallyEtale PΔ Bh := by
    have : IsLocalization ((Submonoid.powers Δ').map (algebraMap P B)) Bh := by
      rw [← Algebra.algebraMapSubmonoid]; exact hlocB
    exact Algebra.FormallyEtale.localization_base (Submonoid.powers Δ') (Rₘ := PΔ) (Sₘ := Bh)
  have : Algebra.FiniteType ℂ PΔ := finiteType_away P Δ'
  have hfp : Algebra.FinitePresentation PΔ Bh :=
    (Algebra.FinitePresentation.of_finiteType (R := PΔ)).1 inferInstance
  have hetB : Algebra.Etale PΔ Bh := ⟨hfe, hfp⟩
  have hinjB : Function.Injective (algebraMap PΔ Bh) := by
    have : IsLocalization ((Submonoid.powers Δ').map (algebraMap P B)) Bh := by
      rw [← Algebra.algebraMapSubmonoid]; exact hlocB
    exact IsLocalization.map_injective_of_injective (Submonoid.powers Δ') PΔ Bh hginj
  -- ascent and extension
  let φ : PΔ →ₐ[ℂ] Bh := IsScalarTower.toAlgHom ℂ PΔ Bh
  have : IsFinite (specHom φ).left := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfinB)
  have : Etale (specHom φ).left := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 hetB)
  have hint : (φ : PΔ →+* Bh).IsIntegral := (RingHom.finite_algebraMap.2 hfinB).to_isIntegral
  have : Surjective (specHom φ).left := ⟨RingHom.IsIntegral.comap_surjective hint hinjB⟩
  have : LocallyOfFiniteType (specOver PΔ).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hREh : RiemannExistenceAffine (specOver Bh) := riemannExistenceAffine_of_finiteEtale (specHom φ) hRE'
  exact riemannExistenceAffine_specOver_of_basicOpen hUB B hh hREh

set_option synthInstance.maxHeartbeats 400000 in
/-- **Riemann existence for every affine scheme of finite type over `ℂ`**, from the two cores. -/
theorem riemannExistenceAffine_of_cores (hUB : NormalUnibranch) (hD : DenseOpenRE)
    (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] : RiemannExistenceAffine Z := by
  refine riemannExistenceAffine_of_normal Z fun p => ?_
  have : IsIntegrallyClosed (compNorm (secRing Z) p) := isIntegrallyClosed_normComp Z p
  have : Module.Finite (secRing Z) (compNorm (secRing Z) p) := finite_compNorm ℂ (secRing Z) p
  have : Algebra.FiniteType ℂ (compNorm (secRing Z) p) :=
    Algebra.FiniteType.trans (S := secRing Z) inferInstance inferInstance
  exact riemannExistenceAffine_specOver_normal hUB hD _

end Artin

end StableAdams.EtaleHomotopyType
