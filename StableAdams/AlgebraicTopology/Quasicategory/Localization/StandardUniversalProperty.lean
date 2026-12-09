module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.UniversalProperty
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.CellCoproduct
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.GraphPushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The standard-localization universal property

For every `X : Cat.{u, u}` and multiplicative `W`, **`stdLocUniversality`** is the
standard-localization universal property `HammockUniversalProperty.StdLocUniversality X W`. It
follows from `stdLocUniversality_of_graph` with `hJ_weak`, `hj_graph`, `hs_graph` and `hpo_graph`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **The standard-localization universal property** `HammockUniversalProperty.StdLocUniversality X W`. -/
theorem stdLocUniversality : HammockUniversalProperty.StdLocUniversality X W :=
  stdLocUniversality_of_graph X W (hJ_weak X W) (hj_graph X W) (hs_graph X W) (hpo_graph X W)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
