module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The augmentation of the standard simplices

In `SSet.{u}`: `Su = Δ[-]`, the constant diagram `cptU` at the point and the augmentations
`augU X : X ⟶ cptU`. `isWeakEquivalence_augSu`: each `Δ[n] ⟶ Δ[0]` is a weak equivalence, by
the contraction of `Δ[n]` onto its last vertex.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.DeltaComma

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.DeltaComma

/-- `S^n = Δ[n]` in `SSet.{u}`. -/
abbrev Su : SimplexCategory ⥤ SSet.{u} := SSet.stdSimplex.{u}

/-- The constant diagram at the point. -/
abbrev cptU : SimplexCategory ⥤ SSet.{u} := (Functor.const _).obj Δ[0]

/-- The augmentation `X ⟶ c*`. -/
def augU (X : SimplexCategory ⥤ SSet.{u}) : X ⟶ cptU.{u} where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **`ε_S : S ⟶ c*` is objectwise weak** (in `SSet.{u}`). -/
theorem isWeakEquivalence_augSu (n : SimplexCategory) :
    SSetW.IsWeakEquivalence ((augU Su.{u}).app n) :=
  isWeakEquivalence_toPoint_of_contraction (lastVertex n.len) _
    (ι₀_stdContraction n.len) (ι₁_stdContraction n.len)

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.DeltaComma
