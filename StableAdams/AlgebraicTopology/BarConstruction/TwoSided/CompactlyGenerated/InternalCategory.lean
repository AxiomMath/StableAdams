module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.CategoryTheory.Monoidal.Permutative.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Categories internal to compactly generated spaces

The weak-Hausdorff-free variant of `ContArrowCat`: compactly generated object and arrow spaces,
continuous source, target and identity, and composition continuous out of the k-ified pullback.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

/-- A category internal to compactly generated spaces (no separation axiom). -/
structure KArrowCat extends ArrowCat.{u} where
  [topOb : TopologicalSpace Ob]
  [topMor : TopologicalSpace Mor]
  cgOb : UCompactlyGeneratedSpace.{u} Ob
  cgMor : UCompactlyGeneratedSpace.{u} Mor
  continuous_src : Continuous src
  continuous_tgt : Continuous tgt
  continuous_ident : Continuous ident
  continuous_comp : @Continuous {p : Mor × Mor // tgt p.1 = src p.2} Mor
    (compactlyGenerated.{u} {p : Mor × Mor // tgt p.1 = src p.2}) topMor
    (fun p => comp p.1.1 p.1.2 p.2)

attribute [instance] KArrowCat.topOb KArrowCat.topMor

end KBar

end StableAdams.SectionedFibrationClassification
