module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPoints
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The global sections and the reduction of a complex scheme

For `Z : Over Spec ℂ`:

* `secRing Z = Γ(Z, ⊤)` with its `ℂ`-algebra structure, and, for `Z.left` affine,
  `affIso Z : Z ≅ Spec Γ(Z, ⊤)` over `Spec ℂ` (`Scheme.isoSpec`);
* `Zred Z = Spec (Γ(Z, ⊤) ⧸ nilradical)` over `Spec ℂ`, which is reduced;
* `ptHomeoOfIso_symm_apply`: the inverse of the point homeomorphism of an isomorphism `e` is
  `ptFunctor.map e.inv`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section red

variable (Z : Over SpecC)

/-- The global sections of `Z` as a complex algebra. -/
def secRing : Type := Γ(Z.left, ⊤)

instance : CommRing (secRing Z) := inferInstanceAs (CommRing Γ(Z.left, ⊤))

instance : Algebra ℂ (secRing Z) := secAlg Z.hom ⊤

/-- The affine model `Z ≅ Spec Γ(Z, ⊤)` over `Spec ℂ`. -/
def affIso [IsAffine Z.left] : Z ≅ specOver (secRing Z) :=
  Over.isoMk Z.left.isoSpec (by
    change Z.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (coef Z.hom ⊤).hom) = Z.hom
    rw [coef_top_eq]
    exact isoSpec_hom_SpecMap Z.hom)

/-- **The reduction** `Spec (Γ(Z, ⊤) ⧸ nilradical)` over `Spec ℂ`. -/
abbrev Zred : Over SpecC := specOver (secRing Z ⧸ nilradical (secRing Z))

instance : IsReduced (Zred Z).left := by
  have : _root_.IsReduced (secRing Z ⧸ nilradical (secRing Z)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  change IsReduced (Spec (.of (secRing Z ⧸ nilradical (secRing Z))))
  infer_instance

omit Z in
lemma ptHomeoOfIso_symm_apply {Z Z' : Over SpecC} (e : Z ≅ Z') (z : ptFunctor.obj Z') :
    (ptHomeoOfIso e).symm z = ptFunctor.map e.inv z := rfl

end red

end Artin

end StableAdams.EtaleHomotopyType
