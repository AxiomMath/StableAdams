module

public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The mapping-path space is homotopy equivalent to the source

For `f : C(X, Y)`, the projection `mappingPathPr f : M_f → X` is a homotopy equivalence with
inverse the constant section `mappingPathConst f` (`mappingPathHomotopyEquiv`): the homotopy
`(t, (x, γ)) ↦ (x, s ↦ γ (t s))` deforms the identity of `M_f` into `const ∘ pr`.
-/

open scoped unitInterval Topology
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

theorem continuous_shrink :
    Continuous fun p : (I × mappingPath f) × I => p.1.2.1.2 (p.1.1 * p.2) := by
  have h1 : Continuous fun p : (I × mappingPath f) × I => p.1.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have h2 : Continuous fun p : (I × mappingPath f) × I => p.1.1 * p.2 :=
    (continuous_fst.comp continuous_fst).mul continuous_snd
  exact continuous_eval.comp (h1.prodMk h2)

/-- The shrinking of the path, as a map `I × M_f → C(I, Y)`. -/
def shrinkPath : C(I × mappingPath f, C(I, Y)) :=
  ContinuousMap.curry ⟨fun p : (I × mappingPath f) × I => p.1.2.1.2 (p.1.1 * p.2), continuous_shrink f⟩

theorem shrink_mem (p : I × mappingPath f) : (p.2.1.1, shrinkPath f p) ∈ mappingPath f := by
  show shrinkPath f p 0 = f p.2.1.1
  change p.2.1.2 (p.1 * 0) = f p.2.1.1
  rw [mul_zero]; exact p.2.2

/-- The deformation `I × M_f → M_f`. -/
def shrinkHom : C(I × mappingPath f, mappingPath f) :=
  ⟨fun p => ⟨(p.2.1.1, shrinkPath f p), shrink_mem f p⟩,
    ((continuous_subtype_val.comp continuous_snd).fst.prodMk (shrinkPath f).continuous).subtype_mk _⟩

/-- **The mapping-path space is homotopy equivalent to the source.** -/
def mappingPathHomotopyEquiv : ContinuousMap.HomotopyEquiv (mappingPath f) X where
  toFun := mappingPathPr f
  invFun := mappingPathConst f
  left_inv := ⟨{ toContinuousMap := shrinkHom f
                 map_zero_left := fun q => by
                   apply Subtype.ext
                   refine Prod.ext rfl ?_
                   ext s
                   change q.1.2 (0 * s) = f q.1.1
                   rw [zero_mul]; exact q.2
                 map_one_left := fun q => by
                   apply Subtype.ext
                   refine Prod.ext rfl ?_
                   ext s
                   change q.1.2 (1 * s) = q.1.2 s
                   rw [one_mul] }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
