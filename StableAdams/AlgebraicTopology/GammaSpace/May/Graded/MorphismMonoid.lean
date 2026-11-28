module

public import StableAdams.Topology.Algebra.Monoid.CGWHProduct
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.NatGrade
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The graded morphism monoids `G_I` and `G_I^+`

For the monoids `G_i` of a graded topological permutative category and a grade
`I = (i₁, …, iₙ)` on `{0, …, n}`, put `μ_I(T) = Σ_{t ∈ T} i_t` and let `𝒯ₙ` be the pointed
subsets with at least two nonzero elements. Then
`G^I = ∏_t G_{i_t}`, `G_I^+ = ∏_{T ∈ 𝒯ₙ} U_v(G_{μ_I(T)})`, `G_I = G^I ×_k G_I^+`, all finite
k-products. `G_I` is a CGWH monoid; `G_I^+` is a group and CGWH monoid whose inversion is
continuous under the value-unit inversion condition; `(G_I^+)^p` (inverse-pair units) is a CGWH
group; `G^I ×_k (G_I^+)^p` is a CGWH monoid. Factors of total grade zero are trivial.
-/

open TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

variable (G : ℕ → Type u) [∀ i, Monoid (G i)] [∀ i, TopologicalSpace (G i)]
variable {n : ℕ} (I : NatGrade (Fin (n + 1)) 0)

/-- The total grade `μ_I(T) = Σ_{t ∈ T} i_t` of a pointed subset. -/
def gradeSum (T : RigidSubset (Fin (n + 1)) 0) : ℕ := ∑ t ∈ T.carrier, I t

variable (n) in
/-- `𝒯ₙ`: pointed subsets of `{0, …, n}` with at least two nonzero elements. -/
def HigherSubsets : Type := {T : RigidSubset (Fin (n + 1)) 0 // 2 ≤ T.deg}

/-- `G^I = ∏_{t ≠ 0} G_{i_t}`. -/
abbrev GSing : Type u := KPi fun t : {t : Fin (n + 1) // t ≠ 0} => G (I t)

/-- `G_I^+ = ∏_{T ∈ 𝒯ₙ} U_v(G_{μ_I(T)})`. -/
abbrev GPlus : Type u := KPi fun T : HigherSubsets n => UnitsV (G (gradeSum I T.1))

/-- `(G_I^+)^p = ∏_{T ∈ 𝒯ₙ} U_p(G_{μ_I(T)})`. -/
abbrev GPlusP : Type u := KPi fun T : HigherSubsets n => UnitsP (G (gradeSum I T.1))

/-- `G_I = G^I ×_k G_I^+`. -/
abbrev GMor : Type u := KProd (GSing G I) (GPlus G I)

/-- The auxiliary product `G^I ×_k (G_I^+)^p`. -/
abbrev GMorP : Type u := KProd (GSing G I) (GPlusP G I)

variable {G}

omit [∀ i, TopologicalSpace (G i)] in
/-- A factor of total grade zero is the trivial group when `G₀` is trivial. -/
lemma subsingleton_unitsV_of_gradeSum_eq_zero [Subsingleton (G 0)] {T : RigidSubset (Fin (n + 1)) 0}
    (hT : gradeSum I T = 0) : Subsingleton (UnitsV (G (gradeSum I T))) := by
  rw [hT]
  exact ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

end StableAdams.SectionedFibrationClassification
