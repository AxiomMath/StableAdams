module

public import StableAdams.RingTheory.IntegralClosure.NormalizationFinite
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.ReducedSubscheme
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalization morphism of an affine finite-type complex scheme

For `Z : Over Spec ℂ` with `Z.left` affine and of finite type, let `A = Γ(Z, ⊤)`.

* `normOver Z = Spec (∏_{𝔭 minimal} (A ⧸ 𝔭)~)` over `Spec ℂ`;
* `normπ Z : normOver Z ⟶ Z`, the normalization morphism (through `affIso Z`);
* **`isFinite_normπ`**, **`surjective_normπ`**: it is finite and surjective;
* `isIntegrallyClosed_normComp`: its factors are integrally closed domains.

This is a finite surjective `π` from a normal scheme, as consumed by the descent chain
`descend_ptHomeo` / `existsUnique_glueIso` / `riemannExistence_of_descended`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable (Z : Over SpecC)

/-- The normalization ring of `Γ(Z, ⊤)`. -/
abbrev normRing : Type := normAlg (secRing Z)

/-- **The normalization** of `Z` as a scheme over `Spec ℂ`. -/
abbrev normOver : Over SpecC := specOver (normRing Z)

/-- The normalization map of rings. -/
def normRingHom : secRing Z →ₐ[ℂ] normRing Z := IsScalarTower.toAlgHom ℂ (secRing Z) (normRing Z)

/-- **The normalization morphism** `normOver Z ⟶ Z`. -/
def normπ [IsAffine Z.left] : normOver Z ⟶ Z := specHom (normRingHom Z) ≫ (affIso Z).inv

instance isIso_affIso_inv_left [IsAffine Z.left] : IsIso (affIso Z).inv.left := by
  change IsIso ((Over.forget _).map (affIso Z).inv)
  infer_instance

lemma normπ_left [IsAffine Z.left] :
    (normπ Z).left = Spec.map (CommRingCat.ofHom (algebraMap (secRing Z) (normRing Z))) ≫
      (affIso Z).inv.left := rfl

/-- **The normalization morphism is finite.** -/
instance isFinite_normπ [IsAffine Z.left] [LocallyOfFiniteType Z.hom] : IsFinite (normπ Z).left := by
  have : Algebra.FiniteType ℂ (secRing Z) := finiteType_chart Z.hom (isAffineOpen_top _)
  have : Module.Finite (secRing Z) (normRing Z) := finite_normAlg ℂ (secRing Z)
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (secRing Z) (normRing Z)))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  rw [normπ_left]
  infer_instance

/-- **The normalization morphism is surjective.** -/
instance surjective_normπ [IsAffine Z.left] : Surjective (normπ Z).left := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (secRing Z) (normRing Z)))) :=
    ⟨surjective_comap_normAlg (secRing Z)⟩
  rw [normπ_left]
  infer_instance

/-- The factors of the normalization are integrally closed. -/
lemma isIntegrallyClosed_normComp (p : minimalPrimes (secRing Z)) :
    IsIntegrallyClosed (compNorm (secRing Z) p) := isIntegrallyClosed_compNorm _ p

end Artin

end StableAdams.EtaleHomotopyType
