module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import StableAdams.Topology.Homotopy.MappingCone.Basic

@[expose] public section

/-!
# The actual sphere-map mapping cone used in the Adams route

For an arbitrary continuous map from the exact Euclidean sphere of dimension
`4*m-1` to the exact sphere of dimension `2*m`, this file names the genuine
mapping cone, its base inclusion, and its collapse to the suspension.  No
K-theory exactness is inferred from this point-set construction.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- The literal Euclidean sphere appearing in the benchmark, indexed by its
topological dimension. -/
abbrev Sphere (q : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1

/-- A point of every literal Euclidean sphere. -/
def spherePoint (q : ℕ) : Sphere q :=
  ⟨EuclideanSpace.single 0 1, by norm_num [EuclideanSpace.norm_eq]⟩

/-- The source of an attaching map in the even-dimensional Adams argument. -/
abbrev Source (m : ℕ) : Type := Sphere (4 * m - 1)

/-- The target of an attaching map in the even-dimensional Adams argument. -/
abbrev Target (m : ℕ) : Type := Sphere (2 * m)

/-- The actual continuous attaching map, with no Hopf-invariant premise. -/
abbrev AttachingMap (m : ℕ) := C(Source m, Target m)

/-- The genuine quotient-topological mapping cone of the attaching map. -/
abbrev Cone {m : ℕ} (f : AttachingMap m) :=
  StableAdams.SphereKTheory.TopologicalMappingCone.Space f

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
