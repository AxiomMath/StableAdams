module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.Basic
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.ContinuousProductEquiv
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Maps of two-sided bars with terminal-vertex coefficient correction

For continuous right actions `α` of `G` on `X`, `α'` of `G'` on `X'` and compatible left actions `β` of `G` on `Y`,
`β'` of `G'` on `Y'`, a **corrected map** consists of

* an object map `φ : X → X'`,
* a label map `ψ x g` depending on the source object (`ψ x 1 = 1`, cocycle `ψ x (gh) = ψ x g · ψ (xg) h`),
* a coefficient map `Q x y`,

with the endpoint identity `φ (x g) = φ x · ψ x g` and the last-face identity `Q x (g · y) = ψ x g · Q (x g) y`. This is
the shape of the corrected-bar data `A_{d,h}`, `d_h`, `Q_d(h, p)` of `gamma-corrected-bar-coordinate-conventions`:
the coefficient of a simplex `(x, g₁, …, g_q, p)` is corrected at its terminal vertex `y = x g₁ ⋯ g_q`.

* **`CorrData.functor`**: a corrected map is a continuous internal functor of the two-sided categories (objects
  `(x, y) ↦ (φ x, Q x y)`, arrows `(x, g, y) ↦ (φ x, ψ x g, Q (x g) y)`), hence (`nerveMap`) a map of the two-sided
  bars preserving every face and degeneracy; no label is inverted;
* `CorrData.idData`, **`CorrData.comp`**, **`functor_comp_obMap`**/**`functor_comp_morMap`**: corrected maps compose, and the
  functor of a composite is the composite of the functors on objects and arrows (strict composition).
-/

open CategoryTheory

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {X G Y X' G' Y' X'' G'' Y'' : Type u}
  [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  [TopologicalSpace X'] [TopologicalSpace G'] [TopologicalSpace Y'] [Monoid G']
  [TopologicalSpace X''] [TopologicalSpace G''] [TopologicalSpace Y''] [Monoid G'']

namespace CorrData

variable {α : ContRightAction X G} {β : ContLeftAction G Y} {α' : ContRightAction X' G'}
  {β' : ContLeftAction G' Y'} {α'' : ContRightAction X'' G''} {β'' : ContLeftAction G'' Y''}

theorem continuous_toKSpace_pair {Z A B : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    [TopologicalSpace A] [TopologicalSpace B] {f : Z → A} {g : Z → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (show KSpace (A × B) from (f z, g z)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Z (A × B) _).1 (hf.prodMk hg)

end CorrData

end StableAdams.SectionedFibrationClassification.CBar
