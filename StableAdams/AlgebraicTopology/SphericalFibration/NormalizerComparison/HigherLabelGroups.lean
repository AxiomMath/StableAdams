module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.Normalizer
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Category
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Topology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher label groups in the graded-May indexing

`JJ n` is the set of nonzero elements of `{0, …, n}`. For a rank `I : JJ n → ℕ`, `KN n I` and
`KGL n I` are the higher label groups `N_I^+ = ∏_T N_{μ_I(T)}` and `GL_I^+ = ∏_T GL_{μ_I(T)}`,
indexed by `T : HigherSubsets n`, with `μ_I(T) = gradeSum (extGrade I) T`.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification Topology CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-- The nonzero elements of `{0, …, n}`. -/
abbrev JJ (n : ℕ) : Type := {t : Fin (n + 1) // t ≠ 0}

instance (n : ℕ) : Finite (HigherSubsets n) := by unfold HigherSubsets; infer_instance

variable (n : ℕ) (I : JJ n → ℕ) (S : RigidSubset (Fin (n + 1)) 0)

/-- `N_I^+ = ∏_T N_{μ_I(T)}`. -/
abbrev KN : Type := ∀ T : HigherSubsets n, NG (gradeSum (extGrade I) T.1)

/-- `GL_I^+ = ∏_T GL_{μ_I(T)}`. -/
abbrev KGL : Type := ∀ T : HigherSubsets n, MatrixUnits (gradeSum (extGrade I) T.1)

end StableAdams.ConnectiveComplexKTheory.Graded
