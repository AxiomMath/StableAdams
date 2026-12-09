module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.BarModelComparison
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The action-bar factor category of `N(ℂ, 𝕊)`

`barN I S` is the action category `B(X_S^I, N^I)` of the action-bar model (`rigidFam`), the
factorwise action of `∏_t N_{i_t}` on `∏_t (𝕊^{i_t} or ∞)`, as a continuous internal category.
`mem_sphSet_false`: every point of the factor `sphSet i false` is the basepoint.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

variable {n : ℕ} (I : Vec n) (S : RS n)

/-- The action-bar factor category `B(X_S^I, N^I)` as a continuous internal category. -/
abbrev barN : KArrowCat.{0} := toKCat (rigidFam n (Iv I) (Sv S)).piα.actionCat

lemma mem_sphSet_false {i : ℕ} {b : Bool} (hb : b = false) {x : SphT i} (hx : x ∈ sphSet i b) : x = sphBase i := by
  subst hb; exact hx

instance instCgMorBarN : UCompactlyGeneratedSpace.{0} (barN I S).Mor := (barN I S).cgMor

end StableAdams.ConnectiveComplexKTheory.GammaBar
