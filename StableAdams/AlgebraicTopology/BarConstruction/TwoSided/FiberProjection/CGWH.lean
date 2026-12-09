module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SingularSet
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CGWH
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry

@[expose] public section

/-!
# Continuity into a `k`-ification from a compact Hausdorff space

`continuous_kspace_of_compact`: a continuous map from a compact Hausdorff space of universe `0` to a
space `Z` is continuous as a map into the `k`-ification `KSpace Z`.
-/

open CategoryTheory

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

/-- Continuity into a `k`-ification from a compact Hausdorff space of universe `0`. -/
theorem continuous_kspace_of_compact {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {Z : Type u}
    [TopologicalSpace Z] {f : K → Z} (hf : Continuous f) : Continuous fun k => (show KSpace Z from f k) := by
  have h := StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace_compHaus (CompHaus.of (ULift.{u} K))
    ⟨fun k => f (ULift.down k), hf.comp continuous_uliftDown⟩
  exact h.comp continuous_uliftUp

variable {F X₀ G Y : Type u} [TopologicalSpace F] [TopologicalSpace X₀] [TopologicalSpace G] [Monoid G]
  [TopologicalSpace Y] {αF : ContRightAction F G} {α₀ : ContRightAction X₀ G} {α : ContRightAction (F × X₀) G}
  {β : ContLeftAction G Y} (hα : ∀ p g, α.act p g = (αF.act p.1 g, α₀.act p.2 g))

end StableAdams.SectionedFibrationClassification.CBar
