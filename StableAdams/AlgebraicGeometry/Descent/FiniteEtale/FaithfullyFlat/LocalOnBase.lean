module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Composite
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FaithfullyFlat.MapDescent
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.ReducedBase
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.CompleteBase
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Transitivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Effectivity is fpqc-local on the base; transport along isomorphisms (E6)

* `essSurj_of_iso_square`: effectivity is invariant under an isomorphism of arrows (a commutative square whose
  horizontal maps are isomorphisms);
* **`essSurj_of_flat_cover`**: for `p` finite surjective and `g` flat, quasi-compact, surjective with
  `finiteEtaleToDescent g` essentially surjective, effectivity of the base change `pullback.snd p g` implies effectivity
  of `p` (Lemma A along `pullback.fst p g`, whose maps descend by `finiteEtaleToDescent_full_of_flat`, and Lemma Comp `essSurj_comp_of_essSurj`).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

section iso

/-- **Transport of effectivity along an isomorphism of arrows.** -/
theorem essSurj_of_iso_square {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
    (hsq : u ≫ p = p' ≫ g) [IsIso u] [IsIso g] [(finiteEtaleToDescent p').EssSurj] :
    (finiteEtaleToDescent p).EssSurj := by
  have := pullFE_full_of_mono u
  have hF' : (pullFE u).Faithful := ⟨fun {_ _} φ φ' h => pullFE_map_injective u φ φ' h⟩
  have := surjective_uR u g hsq
  have hR : (pullFE (uR u g hsq)).Faithful := ⟨fun {_ _} φ φ' h => pullFE_map_injective _ φ φ' h⟩
  exact essSurj_of_square' u g hsq inferInstance hF' hR

end iso

/-- **Effectivity is fpqc-local on the base.** -/
theorem essSurj_of_flat_cover {X S S' : Scheme.{u}} (p : X ⟶ S) (g : S' ⟶ S) [IsFinite p] [Surjective p]
    [Flat g] [QuasiCompact g] [Surjective g] [(finiteEtaleToDescent g).EssSurj]
    [(finiteEtaleToDescent (pullback.snd p g)).EssSurj] : (finiteEtaleToDescent p).EssSurj := by
  have := essSurj_comp_of_essSurj (pullback.snd p g) g
  have : (finiteEtaleToDescent (pullback.fst p g ≫ p)).EssSurj := by
    rw [pullback.condition]; exact this
  exact essSurj_of_comp (pullback.fst p g) p

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
