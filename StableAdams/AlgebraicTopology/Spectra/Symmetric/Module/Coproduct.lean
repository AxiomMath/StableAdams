module

public import StableAdams.AlgebraicTopology.Spectra.Coproduct.Symmetric
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.QuillenAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# True groups of countable coproducts of modules

For an arbitrary monoid `K` in symmetric spectra, **`trueGroupsForgetSigmaIsColimit`**: for every
countable family `M : ℕ → ModK K` and `q : ℤ`, the true groups of the underlying spectrum of `∐ M`
are the direct sum of those of the `M i` along the underlying injections
(`trueGroupsSigmaIsColimit` through `forgetCoprodIso`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge

variable (K : SymmetricSpectrum) [MonObj K]

/-- **True groups of a countable coproduct of modules** along the underlying injections. -/
def trueGroupsForgetSigmaIsColimit (M : ℕ → ModK K) (q : ℤ) :
    IsColimit (Cofan.mk ((trueGroups q).obj ((fgK K).obj (∐ M)))
      fun i => (trueGroups q).map ((fgK K).map (Sigma.ι M i))) :=
  isColimitCofanOfIso _ (trueGroupsSigmaIsColimit (fun i => (fgK K).obj (M i)) q) (fun _ => Iso.refl _)
    ((trueGroups q).mapIso (forgetCoprodIso K M)) fun i => by
      rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp]
      congr 1
      rw [← ι_forgetCoprodIso_inv K M i, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end StableAdams.ConnectiveComplexKTheory.ModStab
