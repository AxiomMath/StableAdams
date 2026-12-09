module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Affine schemes over `Spec ℂ`

For a complex algebra `A`, `specOver A` is `Spec A` over `Spec ℂ`; for an ideal `J` of a complex
algebra `R`, `mkC J : R →ₐ[ℂ] R ⧸ J` is the quotient map.

* `surjective_comap_appTop`: scheme surjectivity of a morphism of affine schemes gives
  surjectivity of the prime-spectrum map of its global sections;
* `isoSpec_hom_SpecMap`, `coef_top_eq`: an affine scheme over `Spec S` and its global sections;
* `specHom φ : Spec B ⟶ Spec A` over `Spec ℂ` for `φ : A →ₐ[ℂ] B`, acting on complex points by
  precomposition (`ptFunctor_map_specHom`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- `Spec A` over `Spec ℂ`. -/
abbrev specOver (A : Type) [CommRing A] [Algebra ℂ A] : Over SpecC := Over.mk (specStr A)

section base

variable {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R)

/-- The quotient map as a complex algebra map. -/
abbrev mkC : R →ₐ[ℂ] R ⧸ J := Ideal.Quotient.mkₐ ℂ J

variable {J} (hJ : J ≤ nilradical R)

end base

/-- **Scheme surjectivity of a morphism of affine schemes is surjectivity of the prime-spectrum
map of global sections.** -/
lemma surjective_comap_appTop {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    [Surjective f] : Function.Surjective (PrimeSpectrum.comap f.appTop.hom) := by
  have h : X.isoSpec.hom ≫ Spec.map f.appTop = f ≫ Y.isoSpec.hom := Scheme.isoSpec_hom_naturality f
  have : Surjective (X.isoSpec.hom ≫ Spec.map f.appTop) := by rw [h]; infer_instance
  have := Surjective.of_comp X.isoSpec.hom (Spec.map f.appTop)
  exact (Spec.map f.appTop).surjective

section affine

/-- An affine scheme over `Spec S` is recovered from its global sections. -/
lemma isoSpec_hom_SpecMap {X : Scheme.{0}} [IsAffine X] {S : CommRingCat.{0}} (f : X ⟶ Spec S) :
    X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso S).inv ≫ f.appTop) = f := by
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
    Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

lemma coef_top_eq {X : Scheme.{0}} (s : X ⟶ SpecC) :
    coef s ⊤ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appTop := by
  change (Scheme.ΓSpecIso _).inv ≫ s.appLE ⊤ (s ⁻¹ᵁ ⊤) le_rfl = _
  rw [Scheme.Hom.appLE_eq_app]
  rfl

end affine

section specHom

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The morphism `Spec B ⟶ Spec A` over `Spec ℂ` of a map of complex algebras. -/
def specHom (φ : A →ₐ[ℂ] B) : specOver B ⟶ specOver A :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : A →+* B))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap])

lemma specHom_left (φ : A →ₐ[ℂ] B) :
    (specHom φ).left = Spec.map (CommRingCat.ofHom (φ : A →+* B)) := rfl

/-- `specHom φ` precomposes complex points with `φ`. -/
lemma ptFunctor_map_specHom (φ : A →ₐ[ℂ] B) (x : AffPt B) :
    ptFunctor.map (specHom φ) (affPtEquiv B x) = affPtEquiv A (AffPt.comap φ x) :=
  (affPtEquiv_comap A φ x).symm

end specHom

end Artin

end StableAdams.EtaleHomotopyType
