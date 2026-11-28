module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LocalizationComparison
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TrivialPathFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonSourceTriangle
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.SmashingLocalization StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

attribute [local instance] symSimplicial

private theorem psiD_jHomotopy {M : Type (u + 1)} [Category.{u} M]
    [ModelCategory M] [SimplicialCategory M] [HasColimitsOfSize.{0, 0} M]
    [HasLimitsOfSize.{0, 0} M] (D : SimplicialModelData M) :
    Nonempty (JHomotopy (PsiD D) (PsiD' D)) := by
  obtain ⟨H, -⟩ := PfProps.jHomotopy_lift (hcPQ M) (hcPQ_rlp D) (LamD D) (LamD' D)
    ((LamD_fac D).trans (LamD'_fac D).symm)
  exact ⟨CTest.JHomotopy.post H (hcPA M ≫ DiscreteHc.hcMap (qIota M))⟩

/-- The localization comparison and its adjustment on ordinary chains
are joined by a walking-isomorphism homotopy using their common lift projection. -/
theorem nativeCentralPsi_jHomotopy (p : ℕ) :
    Nonempty (JHomotopy (nativeCentralPsi p) (nativeCentralPsi' p)) := by
  let := centralModelStructure p
  obtain ⟨H⟩ := psiD_jHomotopy (centralSMD p)
  exact ⟨CTest.JHomotopy.pre H (CoherentNerveUniverseLift.ulNerveIso.{0, 1} (McfS SymmetricSpectrum)).inv⟩

/-- The strict ordinary-chain comparison is reached by a homotopy with
equivalence components after precomposition by the actual unit-square map. -/
theorem nativeCentralOrdinarySquareNerve_jHomotopy (p : ℕ) :
    Nonempty (JHomotopy
      (nativeCentralOrdinarySquareNerve p ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫
        nativeCentralPsi p)
      (nativeCentralOrdinaryLocalization p)) := by
  obtain ⟨H⟩ := nativeCentralPsi_jHomotopy p
  let a := nativeCentralOrdinarySquareNerve p ≫ DiscreteHc.hcMap (nativeCentralReflected p)
  have h₀ : a ≫ nativeCentralPsi p =
      nativeCentralOrdinarySquareNerve p ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫
        nativeCentralPsi p := Category.assoc _ _ _
  have h₁ : a ≫ nativeCentralPsi' p = nativeCentralOrdinaryLocalization p :=
    (Category.assoc _ _ _).trans (nativeCentralOrdinarySquareNerve_psi' p)
  exact h₀ ▸ h₁ ▸ ⟨CTest.JHomotopy.pre H a⟩

private abbrev reflectedNerve (p : ℕ) := hcNerve.{0, 1} (NativeCentralBifSpectrum p)

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

end StableAdams.EvenPicardSpectrum.MayRectification
