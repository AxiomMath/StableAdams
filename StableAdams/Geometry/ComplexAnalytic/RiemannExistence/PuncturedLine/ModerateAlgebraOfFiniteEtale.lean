module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Algebraization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Etale
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Finite
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.ExistsUniqueHom
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraic functions on finite étale covers of `𝔸¹ ∖ S` are the moderate holomorphic functions

* `exists_algHom_of_hom`: a morphism `specOver B ⟶ specOver A` over `Spec ℂ` is `specHom ψ` for a
  `ℂ`-algebra map `ψ : A →ₐ[ℂ] B` (full faithfulness of `Spec`).

Let `R` be a finite étale `A = ℂ[t, 1/∏(t - s)]`-algebra and `pR : AffPt R → ℂ ∖ S` the projection
of complex points. `pR` is a covering with finite fibres (`isCoveringMap_pR`, `finite_pR`).

* **`mem_modAlg_iff`**: a function `b : AffPt R → ℂ` is holomorphic along local sections of `pR` and
  of moderate growth (`b ∈ modAlg S pR`) iff `b = (x ↦ x r)` for some `r : R`.

Proof: `evBHomeo : AffPt R ≃ₜ AffPt (modAlg S pR)` lies over `ℂ ∖ S`. Point full faithfulness
(`existsUnique_overHom_of_continuous_affine`) realizes it and its inverse by algebra maps
`ψ : R → modAlg` and `ψ' : modAlg → R`. On points, `ψ r = (x ↦ x r)` and `ψ (ψ' b) = b`.
-/

noncomputable section

open Set Topology Filter Polynomial CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

section specHomEx

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Morphisms of affine spectra over `Spec ℂ` come from algebra maps. -/
lemma exists_algHom_of_hom (u : specOver B ⟶ specOver A) : ∃ ψ : A →ₐ[ℂ] B, specHom ψ = u := by
  let f := Spec.preimage u.left
  have hf : Spec.map f = u.left := Spec.map_preimage _
  have hc : f.hom.comp (algebraMap ℂ A) = algebraMap ℂ B := by
    have hw : u.left ≫ specStr A = specStr B := Over.w u
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap ℂ A) ≫ f) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
      rw [Spec.map_comp, hf]; exact hw
    have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    simpa using h2
  let ψ : A →ₐ[ℂ] B := AlgHom.mk f.hom (fun c => DFunLike.congr_fun hc c)
  refine ⟨ψ, ?_⟩
  ext1
  change Spec.map (CommRingCat.ofHom f.hom) = u.left
  rw [← hf]
  rfl

end specHomEx

variable (S : Finset ℂ) (R : Type) [CommRing R] [Algebra ℂ R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Module.Finite (AS S) R] [Algebra.Etale (AS S) R]

/-- The structure map `A → R`. -/
abbrev φR : AS S →ₐ[ℂ] R := IsScalarTower.toAlgHom ℂ (AS S) R

/-- The projection of complex points `AffPt R → ℂ ∖ S`. -/
def pR : AffPt R → ((↑S : Set ℂ)ᶜ : Set ℂ) := asPtHomeo S ∘ AffPt.comap (φR S R)

instance isFinite_specHom_φR : IsFinite (specHom (φR S R)).left :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

instance etale_specHom_φR : Etale (specHom (φR S R)).left :=
  HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)

omit [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] in
lemma symm_map_eq (x : AffPt R) :
    (affPtHomeomorph (AS S)).symm (ptFunctor.map (specHom (φR S R)) (affPtHomeomorph R x)) =
      AffPt.comap (φR S R) x := by
  have h1 : ptFunctor.map (specHom (φR S R)) (affPtHomeomorph R x) =
      affPtEquiv (AS S) (AffPt.comap (φR S R) x) :=
    (congrArg (fun y => ptFunctor.map (specHom (φR S R)) y) (affPtHomeomorph_apply R x)).trans
      (ptFunctor_map_specHom _ x)
  rw [h1, affPtHomeomorph_symm_eq, Equiv.symm_apply_apply]

omit [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] in
lemma pR_eq : pR S R = asPtHomeo S ∘ (affPtHomeomorph (AS S)).symm ∘
    ptFunctor.map (specHom (φR S R)) ∘ affPtHomeomorph R := by
  funext x
  exact (congrArg (asPtHomeo S) (symm_map_eq S R x)).symm

theorem isCoveringMap_pR : IsCoveringMap (pR S R) := by
  rw [pR_eq]
  exact (((finite_etale_isCoveringMap _ _ (specHom (φR S R))).1.comp_homeomorph
    (affPtHomeomorph R)).homeomorph_comp (affPtHomeomorph (AS S)).symm).homeomorph_comp (asPtHomeo S)

theorem finite_pR (y : ((↑S : Set ℂ)ᶜ : Set ℂ)) : (pR S R ⁻¹' {y}).Finite := by
  set z := affPtHomeomorph (AS S) ((asPtHomeo S).symm y)
  have h := ((finite_etale_isCoveringMap _ _ (specHom (φR S R))).2 z).preimage
    (affPtHomeomorph R).injective.injOn
  refine h.subset fun x hx => ?_
  have hx' : asPtHomeo S (AffPt.comap (φR S R) x) = y := hx
  change ptFunctor.map (specHom (φR S R)) (affPtHomeomorph R x) = z
  apply (affPtHomeomorph (AS S)).symm.injective
  rw [symm_map_eq, Homeomorph.symm_apply_apply, ← hx', Homeomorph.symm_apply_apply]

section ident

variable {S R}

omit [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] in
lemma comap_evB_eq (x : AffPt R) :
    AffPt.comap (IsScalarTower.toAlgHom ℂ (AS S) (modAlg S (pR S R))) (evBPt (p := pR S R) x) =
      AffPt.comap (φR S R) x :=
  (asPtHomeo S).injective (piBPt_evBPt (p := pR S R) x)

/-- **Algebraic functions on a finite étale cover of `𝔸¹ ∖ S` are exactly its moderate holomorphic
functions.** -/
theorem mem_modAlg_iff (b : AffPt R → ℂ) :
    b ∈ modAlg S (pR S R) ↔ ∃ r : R, b = fun x => x r := by
  classical
  have hp := isCoveringMap_pR S R
  have hfin := finite_pR S R
  set B := modAlg S (pR S R)
  have : Module.Finite (AS S) B := finite_modAlg hp hfin
  have : Algebra.Etale (AS S) B := etale_modAlg hp hfin
  let φB : AS S →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ (AS S) B
  have : IsFinite (specHom φB).left :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : Etale (specHom φB).left :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  let H := evBHomeo hp hfin
  -- `ψ : R → B`
  let σ : ptFunctor.obj (specOver B) → ptFunctor.obj (specOver R) :=
    fun a => affPtEquiv R (H.symm ((affPtEquiv B).symm a))
  have hσe : σ = fun a => affPtHomeomorph R (H.symm ((affPtHomeomorph B).symm a)) := funext fun a =>
    ((congrArg (fun c => affPtEquiv R (H.symm c)) (affPtHomeomorph_symm_eq B a)).symm.trans
      (affPtHomeomorph_apply R _).symm)
  have hσc : Continuous σ := by
    rw [hσe]
    exact (affPtHomeomorph R).continuous.comp (H.symm.continuous.comp (affPtHomeomorph B).symm.continuous)
  have hσ : ∀ a, ptFunctor.map (specHom (φR S R)) (σ a) = ptFunctor.map (specHom φB) a := by
    intro a
    obtain ⟨χ, rfl⟩ := (affPtEquiv B).surjective a
    change ptFunctor.map (specHom (φR S R)) (affPtEquiv R (H.symm ((affPtEquiv B).symm
      (affPtEquiv B χ)))) = _
    rw [Equiv.symm_apply_apply, ptFunctor_map_specHom, ptFunctor_map_specHom]
    congr 1
    have : χ = evBPt (p := pR S R) (H.symm χ) := by
      rw [← evBHomeo_apply hp hfin, Homeomorph.apply_symm_apply]
    conv_rhs => rw [this]
    exact (comap_evB_eq _).symm
  obtain ⟨u, ⟨-, hua⟩, -⟩ := existsUnique_overHom_of_continuous_affine (Z := specOver (AS S))
    (specHom φB) (specHom (φR S R)) σ hσc hσ
  obtain ⟨ψ, rfl⟩ := exists_algHom_of_hom u
  have hψ : ∀ (r : R) (x : AffPt R), ((ψ r : B) : AffPt R → ℂ) x = x r := by
    intro r x
    have h1 := hua (affPtEquiv B (evBPt x))
    rw [ptFunctor_map_specHom] at h1
    have h2 : σ (affPtEquiv B (evBPt x)) = affPtEquiv R x := by
      change affPtEquiv R (H.symm ((affPtEquiv B).symm (affPtEquiv B (evBPt x)))) = _
      rw [Equiv.symm_apply_apply, ← evBHomeo_apply hp hfin, Homeomorph.symm_apply_apply]
    rw [h2] at h1
    have h3 := (affPtEquiv R).injective h1
    have h4 := congrArg (fun χ : AffPt R => χ r) h3
    exact h4
  -- `ψ' : B → R`
  let σ' : ptFunctor.obj (specOver R) → ptFunctor.obj (specOver B) :=
    fun a => affPtEquiv B (H ((affPtEquiv R).symm a))
  have hσe' : σ' = fun a => affPtHomeomorph B (H ((affPtHomeomorph R).symm a)) := funext fun a =>
    ((congrArg (fun c => affPtEquiv B (H c)) (affPtHomeomorph_symm_eq R a)).symm.trans
      (affPtHomeomorph_apply B _).symm)
  have hσc' : Continuous σ' := by
    rw [hσe']
    exact (affPtHomeomorph B).continuous.comp (H.continuous.comp (affPtHomeomorph R).symm.continuous)
  have hσ' : ∀ a, ptFunctor.map (specHom φB) (σ' a) = ptFunctor.map (specHom (φR S R)) a := by
    intro a
    obtain ⟨x, rfl⟩ := (affPtEquiv R).surjective a
    change ptFunctor.map (specHom φB) (affPtEquiv B (H ((affPtEquiv R).symm
      (affPtEquiv R x)))) = _
    rw [Equiv.symm_apply_apply, ptFunctor_map_specHom,
      ptFunctor_map_specHom, evBHomeo_apply]
    exact congrArg _ (comap_evB_eq x)
  obtain ⟨u', ⟨-, hua'⟩, -⟩ := existsUnique_overHom_of_continuous_affine (Z := specOver (AS S))
    (specHom (φR S R)) (specHom φB) σ' hσc' hσ'
  obtain ⟨ψ', rfl⟩ := exists_algHom_of_hom u'
  have hψ' : ∀ (c : B) (x : AffPt R), x (ψ' c) = (c : AffPt R → ℂ) x := by
    intro c x
    have h1 := hua' (affPtEquiv R x)
    rw [ptFunctor_map_specHom] at h1
    have h2 : σ' (affPtEquiv R x) = affPtEquiv B (evBPt x) := by
      change affPtEquiv B (H ((affPtEquiv R).symm (affPtEquiv R x))) = _
      rw [Equiv.symm_apply_apply, evBHomeo_apply]
    rw [h2] at h1
    have h3 := (affPtEquiv B).injective h1
    exact congrArg (fun χ : AffPt B => χ c) h3
  constructor
  · intro hb
    refine ⟨ψ' ⟨b, hb⟩, funext fun x => ?_⟩
    rw [hψ']
  · rintro ⟨r, rfl⟩
    have : (fun x : AffPt R => x r) = ((ψ r : B) : AffPt R → ℂ) := funext fun x => (hψ r x).symm
    rw [this]
    exact (ψ r).2

end ident

end Artin

end StableAdams.EtaleHomotopyType
