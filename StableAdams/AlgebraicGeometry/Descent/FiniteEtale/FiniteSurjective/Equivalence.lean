module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FaithfullyFlat.LocalOnBase
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.FullyFaithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.NoetherianBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite étale schemes satisfy effective descent along finite surjective morphisms

Stacks 41.20.6 (0BTP) for finite étale objects:

* **`finiteEtaleToDescent_isEquivalence`**: for `p : X ⟶ Z` finite and surjective with `Z` affine and `Γ(Z, ⊤)`
  Noetherian, the comparison functor `U ↦ (p^* U, can)` from finite étale `Z`-schemes to descent data for `p` is an
  equivalence (faithful: `finiteEtaleToDescent_faithful`; full: `finiteEtaleToDescent_full`; essentially surjective: `essSurj_of_isNoetherianRing` transported along
  `isoSpec`). No flatness, normality, reducedness, smoothness or section hypothesis is made.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable {X Z : Scheme.{u}} (p : X ⟶ Z) [IsFinite p] [Surjective p]

/-- The ring map of `p` between the section rings. -/
noncomputable def ringMap [IsAffine Z] : Γ(Z, ⊤) ⟶ Γ(X, ⊤) :=
  have : IsAffine X := isAffine_of_isAffineHom p
  Spec.preimage (X.isoSpec.inv ≫ p ≫ Z.isoSpec.hom)

lemma spec_ringMap [IsAffine Z] :
    have : IsAffine X := isAffine_of_isAffineHom p
    Spec.map (ringMap p) = X.isoSpec.inv ≫ p ≫ Z.isoSpec.hom := Spec.map_preimage _

/-- **Effectivity** along a finite surjective morphism to an affine scheme with Noetherian sections. -/
theorem finiteEtaleToDescent_essSurj [IsAffine Z] [IsNoetherianRing Γ(Z, ⊤)] :
    (finiteEtaleToDescent p).EssSurj := by
  have : IsAffine X := isAffine_of_isAffineHom p
  have hs := spec_ringMap p
  have hsq : X.isoSpec.inv ≫ p = Spec.map (ringMap p) ≫ Z.isoSpec.inv := by
    rw [hs]; simp
  have : IsFinite (Spec.map (ringMap p)) := by rw [hs]; infer_instance
  have : Surjective (Spec.map (ringMap p)) := by rw [hs]; infer_instance
  have hfin : (ringMap p).hom.Finite := (IsFinite.SpecMap_iff _).1 inferInstance
  have := essSurj_of_isNoetherianRing (ringMap p) hfin
  exact essSurj_of_iso_square X.isoSpec.inv Z.isoSpec.inv hsq

/-- **Finite étale descent along finite surjective morphisms**: the comparison functor is an equivalence. -/
theorem finiteEtaleToDescent_isEquivalence [IsAffine Z] [IsNoetherianRing Γ(Z, ⊤)] :
    (finiteEtaleToDescent p).IsEquivalence := by
  have := finiteEtaleToDescent_essSurj p
  exact { }

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
