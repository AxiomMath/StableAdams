module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.BarModelComparison
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.Augmentation
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBarKSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular augmentation of the regular bar `B(X, G, G)` is a weak equivalence

For a continuous right action `α` of `G` on `X` (no unit cofibration or properness hypothesis):

* `diagAug_regAug_eq_kBarAug`: the singular diagonal augmentation `diag Sing B(X, G, G) → Sing X`
  of the CGWH regular bar is the KBar augmentation `kBarAug α`;
* **`isWeak_diagAug_regAug`**: it is a weak equivalence, by `isWeak_barAug` (from
  `KRightAction.barAug_homotopyEquiv`).
-/

open CategoryTheory Opposite Topology Simplicial StableAdams.SimplicialSpaceRealization StableAdams.SectionedFibrationClassification

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G] (α : ContRightAction X G)

/-! ### Identification with the KBar contraction -/

/-- Without the identity comparison: the CGWH singular augmentation *is* the KBar one. -/
theorem diagAug_regAug_eq_kBarAug : diagAug (regAug α) = kBarAug α := by
  ext Δ σ
  apply ((TopCat.of X).toSSetObjEquiv Δ).injective
  ext w
  rfl

/-- **The singular diagonal augmentation of the regular bar is a weak equivalence**, transported through the
identification `diagAug_regAug_eq_kBarAug` from the KBar contraction
(`isWeak_barAug`, i.e. `KRightAction.barAug_homotopyEquiv`). No unit cofibration or properness is used. -/
theorem isWeak_diagAug_regAug : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diagAug (regAug α)) := by
  rw [diagAug_regAug_eq_kBarAug]
  have := α.cgX
  exact isWeak_barAug (kRight α)

end StableAdams.ConnectiveComplexKTheory.Principalization
