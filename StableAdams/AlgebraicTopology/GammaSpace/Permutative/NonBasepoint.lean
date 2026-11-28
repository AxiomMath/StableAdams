module

public import StableAdams.CategoryTheory.Monoidal.Permutative.Topological
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open CategoryTheory MonoidalCategory

namespace StableAdams.SequentialMappingCone.OperadicTensor

open StableAdams.SectionedFibrationClassification

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (P : PermCat.{u})

abbrev Slot (n : ℕ) := {i : Fin (n + 1) // i ≠ 0}

def pointed (n : ℕ) : FinPt := ⟨n⟩

end

end StableAdams.SequentialMappingCone.OperadicTensor
