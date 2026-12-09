module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

/-!
# Mapping a `k`-space into a `k`-ification

* `kifyId : kY → Y` is the underlying identity, and `kifyLift g : W → kY` is the lift of a
  continuous map `g : W → Y` out of a `k`-space (`kifyId_comp_kifyLift`).
* `bijective_kifyId_comp_of_isGeneratedBy`: for a `k`-space `W`, post-composition with `kY → Y`
  is a bijection `C(W, kY) → C(W, Y)`.
-/

open Set Topology ContinuousMap StableAdams.ArithmeticFractureSquare.CompactTest

universe u v w w'

namespace StableAdams.ArithmeticFractureSquare.CWHEP

section General

variable {Y : Type v} [TopologicalSpace Y]

/-- The underlying identity `kY → Y`. -/
def kifyId : C(kify.{u} Y, Y) :=
  ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩

@[simp] theorem kifyId_apply (y : kify.{u} Y) : kifyId.{u} y = WithGeneratedByTopology.equiv y :=
  rfl

/-- The lift `W → kY` of a continuous map `W → Y` out of a `k`-space. -/
def kifyLift {W : Type w} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] (g : C(W, Y)) :
    C(W, kify.{u} Y) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ g,
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) g).2 g.continuous⟩

theorem kifyId_comp_kifyLift {W : Type w} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    (g : C(W, Y)) : (kifyId.{u}).comp (kifyLift.{u} g) = g := by
  ext x
  simp [kifyLift]

/-- For a `k`-space `W`, post-composition with `kY → Y` is a bijection `C(W, kY) → C(W, Y)`. -/
theorem bijective_kifyId_comp_of_isGeneratedBy {W : Type w} [TopologicalSpace W]
    [IsGeneratedBy tests.{u} W] :
    Function.Bijective (fun f : C(W, kify.{u} Y) => (kifyId.{u}).comp f) := by
  refine ⟨fun f g h => ?_, fun g => ⟨kifyLift.{u} g, kifyId_comp_kifyLift g⟩⟩
  ext x
  exact WithGeneratedByTopology.equiv.injective (DFunLike.congr_fun h x)

variable {W : Type w} [TopologicalSpace W] (x₀ : W) (y₀ : Y)

end General

end StableAdams.ArithmeticFractureSquare.CWHEP
