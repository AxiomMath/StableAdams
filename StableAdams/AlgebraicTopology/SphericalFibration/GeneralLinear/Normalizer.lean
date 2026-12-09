module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalizer labels

`NG i` is the subgroup `N_i ⊂ GL_i` of monomial matrices, the labels of the normalizer category
`N(ℂ, 𝕊)`, and `NMor` is its type of arrows `∐_i 𝕊^i × N_i`.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-- The normalizer labels `N_i`. -/
abbrev NG (i : ℕ) : Type := monomial (Fin i)

/-- The arrows `∐_i 𝕊^i × N_i`. -/
abbrev NMor : Type := Σ i, SphX i × NG i

end StableAdams.ConnectiveComplexKTheory.Graded
