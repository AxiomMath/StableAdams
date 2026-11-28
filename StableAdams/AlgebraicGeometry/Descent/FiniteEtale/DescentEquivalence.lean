module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.Equivalence
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.ReducedBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Effective descent: descended objects

For `p : X ⟶ Z` finite and surjective with `Z` affine and
`Γ(Z, ⊤)` Noetherian (`finiteEtaleToDescent_isEquivalence`), the usable form of effective descent:

* `descentEquiv p : FiniteEtaleOver Z ≌ Datum p`, the equivalence whose functor is
  `finiteEtaleToDescent p`;
* `descend p : Datum p ⥤ FiniteEtaleOver Z`, the chosen inverse functor, acting on actual
  `Datum.Hom`s; `descObj p D` (an actual finite étale `Z`-scheme) and
  `descCounit p D : (p^* (descObj p D), can) ≅ D`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

section consumer

variable {X Z : Scheme.{u}} (p : X ⟶ Z) [IsFinite p] [Surjective p] [IsAffine Z] [IsNoetherianRing Γ(Z, ⊤)]

/-- **The descent equivalence** `FiniteEtaleOver Z ≌ Datum p` (functor: the actual comparison functor). -/
noncomputable def descentEquiv : FiniteEtaleOver Z ≌ Datum p :=
  have := finiteEtaleToDescent_isEquivalence p
  (finiteEtaleToDescent p).asEquivalence

@[simp] lemma descentEquiv_functor : (descentEquiv p).functor = finiteEtaleToDescent p := rfl

/-- **The chosen descent functor** on actual descent data and their morphisms. -/
noncomputable abbrev descend : Datum p ⥤ FiniteEtaleOver Z := (descentEquiv p).inverse

/-- The chosen descended finite étale `Z`-scheme. -/
noncomputable abbrev descObj (D : Datum p) : FiniteEtaleOver Z := (descend p).obj D

instance (D : Datum p) : IsFinite (descObj p D).obj.hom := (descObj p D).property.1
instance (D : Datum p) : Etale (descObj p D).obj.hom := (descObj p D).property.2

/-- **The θ-compatible descent isomorphism** `(p^* (descObj p D), can) ≅ D`. -/
noncomputable def descCounit (D : Datum p) : (finiteEtaleToDescent p).obj (descObj p D) ≅ D :=
  (descentEquiv p).counitIso.app D

end consumer

/-! ### Base change -/

/-! ### Identity coherence -/

/-! ### Successive base change -/

lemma pullFE_obj_obj_hom' {S S' : Scheme.{u}} (f : S' ⟶ S) (U : FiniteEtaleOver S) :
    ((pullFE f).obj U).obj.hom = pullback.snd U.obj.hom f := rfl

lemma pullFE_obj_obj_left' {S S' : Scheme.{u}} (f : S' ⟶ S) (U : FiniteEtaleOver S) :
    ((pullFE f).obj U).obj.left = pullback U.obj.hom f := rfl

lemma can_V_obj_hom' {X Z : Scheme.{u}} (p : X ⟶ Z) (U : FiniteEtaleOver Z) :
    (can p U).V.obj.hom = pullback.snd U.obj.hom p := rfl

@[simp] lemma pullFE_map_hom' {S S' : Scheme.{u}} (f : S' ⟶ S) {U V : FiniteEtaleOver S} (φ : U ⟶ V) :
    ((pullFE f).map φ).hom = (pb f).map φ.hom := rfl

/-! ### The fixed affine finite-type complex context -/

/-- In the fixed context the sections of the base are Noetherian, so all of the above applies to `p.left`. -/
instance isNoetherianRing_context_inst (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    IsNoetherianRing Γ(Z.left, ⊤) := isNoetherianRing_context Z

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
