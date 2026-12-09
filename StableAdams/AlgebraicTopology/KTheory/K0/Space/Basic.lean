module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Functoriality
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Continuous-projection K₀ of spaces

Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/KTheory/Spaces.lean (SHA256
4f5e776b55c7068ea7d06d8677673307cfacad0b75e72c42ad1c46ac9c69af95),
Apache License 2.0. This specializes projection-cycle K₀ to `C(X, ℂ)` and
defines pullback. No Serre–Swan comparison or Bott and Adams properties are
proved.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- **`K⁰(X)`**, in the campaign's convention `K⁰(X) = K₀(C(X))`.

This is the Grothendieck group of stable projection cycles over `C(X, ℂ)`.
A comparison with a separate vector-bundle K-theory is not given here. -/
abbrev KZeroSpace (X : Type*) [TopologicalSpace X] :=
  KZero C(X, ℂ)

/-- Pullback of continuous functions, as a coefficient `*`-homomorphism.

This is `ContinuousMap.compStarAlgHom'` with `map_one'` and `commutes'`
forgotten, written out rather than coerced: the coercion from a `StarAlgHom`
runs through `NonUnitalAlgHomClass F R A B`, whose scalar ring `R` is a
non-out-param and would have to be guessed by instance search.  Every field
below is `rfl` except the zero, exactly as in the Mathlib definition. -/
noncomputable def pullbackCoeffHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(Y, ℂ) →⋆ₙ+* C(X, ℂ) where
  toFun g := g.comp f
  map_mul' _ _ := rfl
  map_zero' := ContinuousMap.zero_comp f
  map_add' _ _ := rfl
  map_star' _ := rfl

/-- **`K⁰` is contravariant in the space.** -/
noncomputable def KZeroSpace.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : KZeroSpace Y →+ KZeroSpace X :=
  KZero.map (pullbackCoeffHom f)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
