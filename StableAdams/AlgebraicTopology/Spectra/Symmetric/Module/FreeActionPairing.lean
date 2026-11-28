module

public import StableAdams.CategoryTheory.Monoidal.Mod.FreeLeftAction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.QuillenAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The action generator as a module map

For an arbitrary monoid `K` and `b : 𝟙 ⟶ K ⊗ X`, **`actionGeneratorHom b`** is the `K`-linear map
`K ⟶ K ⊗ X` corresponding to `b` through rank one; its underlying map is the native
`actionGenerator b` (`actionGeneratorHom_hom`). `adjK_homEquiv_eq` identifies the hom equivalence
of the free/forgetful adjunction `adjK K` with `freeModuleHomEquiv`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.MonoidalStableHomotopyCategory

variable {K : SymmetricSpectrum} [MonObj K]

theorem adjK_homEquiv_eq (X : SymmetricSpectrum) (M : ModK K) :
    (adjK K).homEquiv X M = freeModuleHomEquiv X M :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) M

/-- The `K`-linear map `K ⟶ K ⊗ X` with generator `b`. -/
def actionGeneratorHom {X : SymmetricSpectrum} (b : 𝟙_ SymmetricSpectrum ⟶ K ⊗ X) :
    Mod.regular K ⟶ (frK K).obj X :=
  (regularFreeIso K).inv ≫ ((adjK K).homEquiv _ ((frK K).obj X)).symm b

theorem actionGeneratorHom_hom {X : SymmetricSpectrum} (b : 𝟙_ SymmetricSpectrum ⟶ K ⊗ X) :
    (actionGeneratorHom b).hom = actionGenerator b := by
  unfold actionGeneratorHom; rw [adjK_homEquiv_eq]; rfl

end StableAdams.ConnectiveComplexKTheory.ModStab
