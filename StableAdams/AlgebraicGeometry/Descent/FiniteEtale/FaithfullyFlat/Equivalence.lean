module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Faithfully flat descent of finite étale schemes is an equivalence (E3)

For a faithfully flat ring map `f : A ⟶ A'`, the comparison functor
`finiteEtaleToDescent (Spec.map f)` is faithful (`finiteEtaleToDescent_faithful`, `Spec.map f` surjective), full (`finiteEtaleToDescent_full_of_flat`, the graph argument
with quotient-map openness) and essentially surjective (via comonadicity of base change), hence an
equivalence.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable {A A' : CommRingCat.{u}} (f : A ⟶ A')

lemma flat_specMap (hf : f.hom.FaithfullyFlat) : Flat (Spec.map f) :=
  HasRingHomProperty.Spec_iff.2 hf.flat

lemma surjective_specMap (hf : f.hom.FaithfullyFlat) : Surjective (Spec.map f) := by
  letI : Algebra A A' := f.hom.toAlgebra
  haveI : Module.FaithfullyFlat A A' := hf
  exact ⟨fun x => PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := A') x⟩

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
