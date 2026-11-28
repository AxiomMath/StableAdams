module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `genI`-injective maps are level weak equivalences

`levelW_of_rlp_genI`: every map with the right lifting property against `genI` (a projective level
trivial fibration) is a level weak equivalence.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Level weak equivalences of the projective factorization's second factor. -/
lemma levelW_of_rlp_genI {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : genI.rlp p) : levelW p :=
  ((levelF_levelW_iff p).2 ((rlp_genI_iff p).1 hp)).2

end

end StableAdams.ConnectiveComplexKTheory.SymStab
