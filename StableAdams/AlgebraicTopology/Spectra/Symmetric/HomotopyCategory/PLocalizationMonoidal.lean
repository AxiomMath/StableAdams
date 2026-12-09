module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PLocalizationMonoidal
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymStab

@[instance_reducible]
def localToPMonoidal (p : ℕ) : (toP p).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp cofibrantToMonoidalHo
    (WCW WOmega) (toP p) (obPF p)

attribute [local instance] localToPMonoidal

end StableAdams.PLocalizationMonoidal
