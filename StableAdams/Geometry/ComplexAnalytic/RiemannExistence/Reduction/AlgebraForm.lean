module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence for `Spec A` in algebra form

`riemannExistenceAffine_of_coverModel` turns algebra-level algebraizations into
`RiemannExistenceAffine (specOver A)`. This file proves the converse.

* `gammaSpecAlg`: the map `A → Γ(Spec A, ⊤)` as a map of complex algebras.
* **`algebraization_of_riemannExistence`**: if `RiemannExistenceAffine (specOver A)`, then every
  surjective finite covering `fA : E → AffPt A` is, compatibly, `AffPt C → AffPt A` for a finite étale
  `θ : A →ₐ[ℂ] C`.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- `A → Γ(Spec A, ⊤)` as a map of complex algebras. -/
def gammaSpecAlg : @AlgHom ℂ A Γ(Spec (.of A), ⊤) _ _ _ _ (secAlg (specStr A) ⊤) :=
  @AlgHom.mk ℂ A Γ(Spec (.of A), ⊤) _ _ _ _ (secAlg (specStr A) ⊤)
    (Scheme.ΓSpecIso (.of A)).inv.hom fun c => by
      have h1 := congrArg CommRingCat.Hom.hom (coef_top_comp_ΓSpecIso A)
      have e := RingHom.congr_fun h1 c
      calc (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap ℂ A c)
          = (Scheme.ΓSpecIso (.of A)).inv.hom
              ((coef (specStr A) ⊤ ≫ (Scheme.ΓSpecIso (.of A)).hom).hom c) := by rw [e]; rfl
        _ = (coef (specStr A) ⊤).hom c := by simp

lemma fromTopChart_eq (ξ : ChartPt (specStr A) ⊤) :
    fromTopChart A ξ = @AffPt.comap _ _ _ _ _ (secAlg (specStr A) ⊤) (gammaSpecAlg A) ξ := rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- **Algebraizations from Riemann existence.** -/
theorem algebraization_of_riemannExistence [Algebra.FiniteType ℂ A]
    (hRE : RiemannExistenceAffine (specOver A)) (E : Type) [TopologicalSpace E] (fA : E → AffPt A)
    (hcov : IsCoveringMap fA) (hsurj : Function.Surjective fA) (hfin : ∀ z, (fA ⁻¹' {z}).Finite) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : A →ₐ[ℂ] C),
      θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧ ∃ eC : AffPt C ≃ₜ E, ∀ w, fA (eC w) = AffPt.comap θ w := by
  classical
  let h : AffPt A ≃ₜ ptFunctor.obj (specOver A) := affPtHomeomorph A
  let ET : TopCat.{0} := TopCat.of E
  let f : ET ⟶ ptFunctor.obj (specOver A) := TopCat.ofHom ⟨fun x => h (fA x), h.continuous.comp hcov.continuous⟩
  have hcov' : IsCoveringMap f := hcov.homeomorph_comp h
  have hsurj' : Function.Surjective f := h.surjective.comp hsurj
  have hfin' : ∀ z, (f ⁻¹' {z}).Finite := fun z => by
    have : f ⁻¹' {z} = fA ⁻¹' {h.symm z} := by
      ext x
      change h (fA x) = z ↔ fA x = h.symm z
      exact ⟨fun hx => by rw [← hx, Homeomorph.symm_apply_apply], fun hx => by
        rw [hx, Homeomorph.apply_symm_apply]⟩
    rw [this]; exact hfin _
  obtain ⟨W, g, hgf, hge, -, e, he⟩ := hRE ET f hcov' hsurj' hfin'
  let s := W.hom
  let t := specStr A
  let fs := g.left
  have hf : fs ≫ t = s := Over.w g
  let _ : Algebra ℂ Γ(W.left, fs ⁻¹ᵁ ⊤) := secAlg s (fs ⁻¹ᵁ ⊤)
  let _ : Algebra ℂ Γ(Spec (.of A), ⊤) := secAlg t ⊤
  let θ : A →ₐ[ℂ] Γ(W.left, fs ⁻¹ᵁ ⊤) := (finAlg s t fs hf).comp (gammaSpecAlg A)
  refine ⟨Γ(W.left, fs ⁻¹ᵁ ⊤), inferInstance, inferInstance, θ, ?_, ?_, ?_⟩
  · change ((finAlg s t fs hf).toRingHom.comp (gammaSpecAlg A).toRingHom).Finite
    refine (finite_finAlg s t fs hf).comp ?_
    exact RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective
  · change ((finAlg s t fs hf).toRingHom.comp (gammaSpecAlg A).toRingHom).Etale
    have h1 : (fs.appLE ⊤ (fs ⁻¹ᵁ ⊤) le_rfl).hom.Etale := by
      have : IsAffine W.left := isAffine_of_isAffineHom g.left
      have := HasRingHomProperty.appTop (P := @Etale) fs hge
      rwa [Scheme.Hom.appLE_eq_app] at *
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.bijective) h1
  · refine ⟨(cX s fs).trans e, fun w => ?_⟩
    apply h.injective
    let x : ptFunctor.obj W := (cX s fs) w
    have h2 : h (fA (e x)) = ptFunctor.map g x := he x
    change h (fA (e x)) = _
    rw [h2]
    change Pt.map s fs hf ((cX s fs) w) = _
    rw [Pt_map_eq s t fs hf]
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    change cY t _ = affPtHomeomorph A _
    rw [show AffPt.comap θ w = fromTopChart A (AffPt.comap (finAlg s t fs hf) w) from rfl]
    change chartTopHomeomorph A _ = (topChartHomeomorph A).trans (chartTopHomeomorph A) _
    rw [Homeomorph.trans_apply]
    congr 1
    exact ((topChartHomeomorph A).apply_symm_apply _).symm

end Artin

end StableAdams.EtaleHomotopyType
