module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The morphism of spectra of an algebra map, on complex points

* `specHom φ`: the morphism `Spec B → Spec A` over `ℂ` of a `ℂ`-algebra map `φ : A → B`;
* `specHom_pt`: under the affine point homeomorphisms `affPtHomeomorph`, it acts on complex points
  by `comap φ`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Set

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The morphism of spectra over `ℂ`. -/
def specHom (φ : A →ₐ[ℂ] B) : Over.mk (specStr B) ⟶ Over.mk (specStr A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : A →+* B))) (by
    show Spec.map _ ≫ specStr A = specStr B
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap])

lemma specHom_pt (φ : A →ₐ[ℂ] B) (x : AffPt B) :
    ptFunctor.map (specHom φ) (affPtHomeomorph B x) = affPtHomeomorph A (AffPt.comap φ x) := by
  rw [affPtHomeomorph_apply, affPtHomeomorph_apply, affPtEquiv_comap]
  rfl

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
