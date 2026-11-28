/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.Finite
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteInjective
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapGerm
import StableAdams.RingTheory.Etale.GenericEtale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic covering of a family killed by a hypersurface, over its localized base

* **`isCoveringMapOn_comap_away`**: for a finite `ℂ`-algebra map `φ : A → B` with `A` of finite type, étale after
  inverting `h ∈ A`, the map of complex points is a covering over `{h ≠ 0}`. `isCoveringMapOn_coordMap`
  proves this for a polynomial base; here the base is any finite-type algebra, with the same proof (closed-map
  criterion with `isClosedMap_comap`, `finite_fibre_comap`, `isLocHomeo_comap_etale` and
  `isOpenEmbedding_restrictAway`).
* `locBaseAlg G c`: `locBaseMap` as a `ℂ`-algebra map `ℂ[y][1/c] → S[1/G c]`.
* **`exists_locBase_cover`**: let `S` be reduced, `G : ℂ[x₀, y] → S` finite, `G H = 0` and `c = lc_{x₀}(H) ≠ 0`. Then
  there is `h ≠ 0` in `ℂ[y][1/c]` such that the points of `S[1/G c]` form a covering of `{h ≠ 0}` in the points of
  `ℂ[y][1/c]`. This uses generic étaleness `exists_etale_away` over the domain `ℂ[y][1/c]` and `locBaseMap_finite`.

This is the covering of the low-dimensional components of a restricted family, which are killed by a hypersurface
not in Noether position. The base map is the original one: `x₀` and the base coordinates are unchanged.
-/

noncomputable section

open MvPolynomial Topology StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Finite and étale away from `h` gives a covering of complex points over `{h ≠ 0}`, over any finite-type base.** -/
theorem isCoveringMapOn_comap_away {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] (φ : A →ₐ[ℂ] B) (hfin : (φ : A →+* B).Finite) (h : A)
    (het : ((algebraMap B (Localization.Away (φ h))).comp (φ : A →+* B)).Etale) :
    IsCoveringMapOn (AffPt.comap φ) {x : AffPt A | x h ≠ 0} := by
  have : T2Space (AffPt B) := AffPt.isEmbedding_eval.t2Space
  let ψ : A →ₐ[ℂ] Localization.Away (φ h) := (IsScalarTower.toAlgHom ℂ B (Localization.Away (φ h))).comp φ
  have hψ : IsLocalHomeomorph (AffPt.comap ψ) := isLocHomeo_comap_etale ψ het
  have hfac : AffPt.comap φ ∘ restrictAway (φ h) = AffPt.comap ψ := funext fun _ => rfl
  have hloc : IsLocalHomeomorphOn (AffPt.comap φ) (restrictAway (φ h) '' Set.univ) :=
    IsLocalHomeomorphOn.of_comp_right (by rw [hfac]; exact hψ.isLocalHomeomorphOn)
      (isOpenEmbedding_restrictAway (φ h)).1.isLocalHomeomorph.isLocalHomeomorphOn
  have hpre : AffPt.comap φ ⁻¹' {x : AffPt A | x h ≠ 0} = restrictAway (φ h) '' Set.univ := by
    rw [Set.image_univ, range_restrictAway]
    rfl
  refine (isClosedMap_comap φ hfin).isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => finite_fibre_comap φ hfin x) ?_
  rw [hpre]
  exact hloc

variable {m' : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] S)
  (c : MvPolynomial (Fin m') ℂ)

/-- **The localized base map as a `ℂ`-algebra map.** -/
def locBaseAlg : Localization.Away c →ₐ[ℂ] Localization.Away (baseHomG G c) :=
  { locBaseMap G c with
    commutes' := fun a => by
      change locBaseMap G c (algebraMap (MvPolynomial (Fin m') ℂ) _ (MvPolynomial.C a)) = _
      rw [locBaseMap_algebraMap]
      change algebraMap S _ (G (rename Fin.succ (MvPolynomial.C a))) = _
      rw [rename_C]
      change algebraMap S _ (G (algebraMap ℂ _ a)) = _
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

lemma locBaseAlg_toRingHom : (locBaseAlg G c : Localization.Away c →+* Localization.Away (baseHomG G c)) =
    locBaseMap G c := rfl

/-- **Generic covering of a finite family killed by a hypersurface, over its localized base.** -/
theorem exists_locBase_cover [IsReduced S] (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S).Finite)
    {H : MvPolynomial (Fin (m' + 1)) ℂ} (hGH : G H = 0) (hc0 : lcX H ≠ 0) :
    ∃ h : Localization.Away (lcX H), h ≠ 0 ∧
      IsCoveringMapOn (AffPt.comap (locBaseAlg G (lcX H))) {x | x h ≠ 0} := by
  set c := lcX H with hc
  set P := Localization.Away c
  set S' := Localization.Away (baseHomG G c)
  have : IsDomain P := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hc0)
  have : CharZero P := charZero_of_injective_algebraMap (algebraMap ℂ P).injective
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing (Submonoid.powers c) P inferInstance
  have : Algebra.FiniteType ℂ P := inferInstance
  have : IsReduced S' := inferInstance
  let : Algebra P S' := (locBaseMap G c).toAlgebra
  have hfin := locBaseMap_finite G c hG hGH hc.symm
  have : Module.Finite P S' := hfin
  have : Algebra.IsIntegral P S' := Algebra.IsIntegral.of_finite P S'
  obtain ⟨h, hh0, het⟩ := exists_etale_away P S'
  refine ⟨h, hh0, isCoveringMapOn_comap_away (locBaseAlg G c) hfin h ?_⟩
  have h1 := RingHom.etale_algebraMap.2 het
  rw [IsScalarTower.algebraMap_eq P S' (Localization.Away (algebraMap P S' h))] at h1
  exact h1

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
