module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.DerivedFreeAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Coproduct.Symmetric
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.QuillenAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# True stable groups on the localized module category

For an arbitrary monoid `K` with `modModel K`, **`modTrueGroupsLoc q`**: the true stable groups
`π_q(ωRep U -)` of the underlying spectrum descend to the localized module category (they invert
`WK`, `modTrueGroups_inverts`), with `modTrueGroupsLoc_map_Q`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge

variable {K : SymmetricSpectrum} [MonObj K]

attribute [local instance] stableModelStructure modModel

theorem modTrueGroups_inverts (q : ℤ) : (weakEquivalences (ModK K)).IsInvertedBy (fgK K ⋙ trueGroups q) :=
  fun _ _ f hf => (module_weak_iff_trueGroups K f).1 hf q

variable (K) in
/-- **The true groups on the localized module category.** -/
def modTrueGroupsLoc (q : ℤ) : (weakEquivalences (ModK K)).Localization ⥤ AddCommGrpCat.{0} :=
  Localization.Construction.lift (fgK K ⋙ trueGroups q) (modTrueGroups_inverts q)

theorem modTrueGroupsLoc_map_Q (q : ℤ) {M N : ModK K} (f : M ⟶ N) :
    (modTrueGroupsLoc K q).map ((LK K).map f) = (trueGroups q).map ((fgK K).map f) := by
  change 𝟙 _ ≫ (trueGroups q).map ((fgK K).map f) = _
  exact Category.id_comp _

end StableAdams.ConnectiveComplexKTheory.ModStab
