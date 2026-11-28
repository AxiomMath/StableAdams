module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual forward parametric Bott splitting map

The first coordinate is pulled back from the parameter space. The second is
multiplied by the fixed reduced Bott class. Restriction to the north-pole
slice recovers the first coordinate; this gives the normalization that a
future inverse must satisfy.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal

open KTheory

/-- The parameter slice through the selected north pole of the literal
metric two-sphere. -/
def northSlice (X : Type*) [TopologicalSpace X] : C(X, X × SphereTwo) :=
  ⟨fun x => (x, bottNorth), continuous_id.prodMk continuous_const⟩

@[simp] theorem first_comp_northSlice (X : Type*) [TopologicalSpace X] :
    (first X).comp (northSlice X) = ContinuousMap.id X := by
  ext x
  rfl

@[simp] theorem second_comp_northSlice (X : Type*) [TopologicalSpace X] :
    (second X).comp (northSlice X) = ContinuousMap.const X bottNorth := by
  ext x
  rfl

/-- The literal first-coordinate pullback has the north-pole restriction as
a left inverse. -/
theorem northSlice_first (X : Type*) [TopologicalSpace X]
    (a : KZeroSpace X) :
    KZeroSpace.map (northSlice X) (KZeroSpace.map (first X) a) = a := by
  calc
    _ = KZeroSpace.map ((first X).comp (northSlice X)) a :=
      (DFunLike.congr_fun (KZeroSpace.map_comp (northSlice X) (first X)) a).symm
    _ = KZeroSpace.map (ContinuousMap.id X) a := by rw [first_comp_northSlice]
    _ = a := DFunLike.congr_fun (KZeroSpace.map_id X) a

/-- The actual external Bott transform vanishes on the north-pole slice
because its Bott factor is pointed reduced there. -/
theorem northSlice_bottExternalTransform_zero
    (X : Type*) [TopologicalSpace X] (a : KZeroSpace X) :
    KZeroSpace.map (northSlice X) (bottExternalTransform X a) = 0 := by
  rw [bottExternalTransform_apply, KZeroSpace.map_product]
  have hsecond : KZeroSpace.map (northSlice X)
      (KZeroSpace.map (second X) (bottReducedKZero bottNorth).1) = 0 := by
    calc
      _ = KZeroSpace.map ((second X).comp (northSlice X))
          (bottReducedKZero bottNorth).1 :=
        (DFunLike.congr_fun (KZeroSpace.map_comp (northSlice X) (second X))
          (bottReducedKZero bottNorth).1).symm
      _ = KZeroSpace.map (ContinuousMap.const X bottNorth)
          (bottReducedKZero bottNorth).1 := by rw [second_comp_northSlice]
      _ = KZeroSpace.constant X
          (KZeroSpace.pointEval bottNorth (bottReducedKZero bottNorth).1) :=
        DFunLike.congr_fun (KZeroSpace.map_const bottNorth)
          (bottReducedKZero bottNorth).1
      _ = 0 := by rw [(bottReducedKZero bottNorth).2, map_zero]
  rw [hsecond]
  exact map_zero (KZeroSpace.product X _)

/-- The precise finite projection-cycle forward map whose inverse is needed
for parametric Bott periodicity. -/
def bottSplittingForward (X : Type*) [TopologicalSpace X] :
    KZeroSpace X × KZeroSpace X →+ KZeroSpace (X × SphereTwo) :=
  (KZeroSpace.map (first X)).coprod (bottExternalTransform X)

@[simp] theorem bottSplittingForward_apply (X : Type*) [TopologicalSpace X]
    (a b : KZeroSpace X) :
    bottSplittingForward X (a, b) =
      KZeroSpace.map (first X) a + bottExternalTransform X b := rfl

/-- Restriction of the actual forward splitting to the north-pole slice
recovers the first input class exactly. -/
theorem northSlice_bottSplittingForward (X : Type*) [TopologicalSpace X]
    (a b : KZeroSpace X) :
    KZeroSpace.map (northSlice X) (bottSplittingForward X (a, b)) = a := by
  rw [bottSplittingForward_apply, map_add, northSlice_first,
    northSlice_bottExternalTransform_zero, add_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
