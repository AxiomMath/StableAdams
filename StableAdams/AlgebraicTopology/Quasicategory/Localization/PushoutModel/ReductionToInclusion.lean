module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Subcomplex
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexFactorization
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The standard-localization universality from statement (2a)

`stdLocUniversality_of_2a`: if `skIn X W = S(𝔖 kIn) : S(𝔖 N C, 𝔖 N W) ⥤ S(𝔖 K_W, 𝔖 L')` is a weak
equivalence on every hom (statement (2a)), then `HammockUniversalProperty.StdLocUniversality X W`
holds.
-/

open CategoryTheory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **`StdLocUniversality X W` from (2a).** -/
theorem stdLocUniversality_of_2a
    (h2a : ∀ a b : SCatM (markN X W), SSetW.IsWeakEquivalence ((skIn X W).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  stdLocUniversality_of_skIn_ell X W h2a (ell_markK_weak X W)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
