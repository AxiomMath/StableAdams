module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.Topology.Algebra.UnitaryGroup.GLFirstColumnFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The honest label group of the realized `(𝒟, GL)` rigid action

`HG I = ∏_t GL_{I t}(ℂ) × ∏_k GL_{μ_I(T_k)}(ℂ)` is the honest label group at a grading `I`. The
complex matrix spaces are locally compact (`matLC`).
-/

noncomputable section

open CategoryTheory Topology AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

instance matLC (k : ℕ) : LocallyCompactSpace (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → ℂ))

instance : Subsingleton (PDGL.GP 0) := BlockPres.subsingleton_GP_zero (P := PDGL)

variable {n : ℕ} (I : Fin n → ℕ)

/-- The honest label group `∏_t GL_{I t}(ℂ) × ∏_k GL_{μ_I(T_k)}(ℂ)`. -/
abbrev HG : Type :=
  (∀ t : Fin n, GLm (I t)) × ∀ k : Fin (Fintype.card (CompSub n)), GLm (StableAdams.AlgebraicPermutativeCategories.GradedPermCat.muI I (compEnum n k).1)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
