module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiberwiseDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence from cover models

`riemannExistenceAffine_of_coverModel`: if every finite covering `E → AffPt A` with `E` nonempty
is, compatibly, the point space of a finite étale `A`-algebra, then
`RiemannExistenceAffine (specOver A)`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Artin

set_option synthInstance.maxHeartbeats 400000 in
/-- **Riemann existence from cover models.** -/
theorem riemannExistenceAffine_of_coverModel (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A]
    (h : ∀ (E : Type) [TopologicalSpace E] (fA : E → AffPt A), IsCoveringMap fA →
      (∀ z, (fA ⁻¹' {z}).Finite) → Nonempty E →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : A →ₐ[ℂ] C),
        θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧
        ∃ eC : AffPt C ≃ₜ E, ∀ w, fA (eC w) = AffPt.comap θ w) :
    RiemannExistenceAffine (specOver A) := by
  classical
  intro E f hcov hsurj hfin
  have hlft : LocallyOfFiniteType (specOver A).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  let ptZ : ptFunctor.obj (specOver A) ≃ₜ AffPt A := (affPtHomeomorph A).symm
  let fA : E → AffPt A := fun x => ptZ (f x)
  have hcA : IsCoveringMap fA := hcov.homeomorph_comp ptZ
  have hfinA : ∀ z, (fA ⁻¹' {z}).Finite := fun z => by
    have : fA ⁻¹' {z} = f ⁻¹' {ptZ.symm z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, fA]
      exact ⟨fun hx => by rw [← hx, Homeomorph.symm_apply_apply], fun hx => by
        rw [hx, Homeomorph.apply_symm_apply]⟩
    rw [this]
    exact hfin _
  by_cases hE : Nonempty E
  · obtain ⟨C, _, _, θ, hθf, hθe, eC, heC⟩ := h E fA hcA hfinA hE
    have hgf : IsFinite (specHom θ).left := (IsFinite.SpecMap_iff _).2 hθf
    let e : ptFunctor.obj (specOver C) ≃ₜ E := (affPtHomeomorph C).symm.trans eC
    have he : ∀ w, f (e w) = ptFunctor.map (specHom θ) w := by
      intro w
      obtain ⟨χ, rfl⟩ := (affPtEquiv C).surjective w
      apply ptZ.injective
      have hχ : (affPtHomeomorph C).symm (affPtEquiv C χ) = χ := by
        rw [affPtHomeomorph_symm_eq, Equiv.symm_apply_apply]
      change fA (eC ((affPtHomeomorph C).symm (affPtEquiv C χ))) = _
      rw [hχ, heC, ptFunctor_map_specHom]
      change _ = (affPtHomeomorph A).symm (affPtEquiv A (AffPt.comap θ χ))
      rw [affPtHomeomorph_symm_eq, Equiv.symm_apply_apply]
    refine ⟨specOver C, specHom θ, hgf, HasRingHomProperty.Spec_iff.2 hθe, ?_, e, he⟩
    refine surjective_of_surjective_ptFunctor_map _ fun z => ?_
    obtain ⟨x, rfl⟩ := hsurj z
    exact ⟨e.symm x, by rw [← he, Homeomorph.apply_symm_apply]⟩
  · rw [not_nonempty_iff] at hE
    have : IsEmpty (ptFunctor.obj (specOver A)) := ⟨fun z => by
      obtain ⟨x, -⟩ := hsurj z
      exact hE.elim x⟩
    refine ⟨specOver A, 𝟙 _, ?_, ?_, ?_, Homeomorph.empty, fun w => isEmptyElim w⟩
    · change IsFinite (𝟙 _); infer_instance
    · change Etale (𝟙 _); infer_instance
    · change Surjective (𝟙 _); infer_instance

end Artin

end StableAdams.EtaleHomotopyType
