module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The external Bott map on `K⁰(ℂP¹ × Y)`

* `bottY Y`: the reduced Hopf class `bott` pulled back to `ℂP¹ × Y` along the first projection;
* `bottExt z = pr₁^*(H - 1) · pr₂^* z ∈ K⁰(ℂP¹ × Y)`, the external Bott map.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

open Hopf

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

/-- The pulled-back reduced Hopf class on `ℂP¹ × Y`. -/
def bottY (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : KZeroS (Grass 1 2 × Y) :=
  kpullS (ContinuousMap.fst : C(Grass 1 2 × Y, Grass 1 2)) bott

/-- **The external Bott map** `z ↦ pr₁^*(H - 1) · pr₂^* z`. -/
def bottExt (z : KZeroS Y) : KZeroS (Grass 1 2 × Y) :=
  bottY Y * kpullS (ContinuousMap.snd : C(Grass 1 2 × Y, Y)) z

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
