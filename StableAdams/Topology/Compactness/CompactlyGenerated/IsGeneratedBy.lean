module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

@[expose] public section

/-!
# The two compact-generation models agree

`StableAdams.ArithmeticFractureSquare.CompactTest` uses `IsGeneratedBy tests.{u}` (final topology of all maps from compact
Hausdorff spaces in `CompHaus.{u}`), while the `StableAdams.SectionedFibrationClassification` CGWH model
uses Mathlib's `UCompactlyGeneratedSpace.{u}`. Both are the same
condition, and the two generated topologies coincide.
-/

open Topology

universe u v

namespace StableAdams.ArithmeticFractureSquare.CompactTest

theorem generatedBy_tests_eq_compactlyGenerated (X : Type v) [TopologicalSpace X] :
    TopologicalSpace.generatedBy tests.{u} (Y := X) = TopologicalSpace.compactlyGenerated.{u} X := by
  rw [TopologicalSpace.generatedBy_eq_coinduced]
  rfl

theorem isGeneratedBy_iff_uCompactlyGeneratedSpace (X : Type v) [t : TopologicalSpace X] :
    IsGeneratedBy tests.{u} X ↔ UCompactlyGeneratedSpace.{u} X := by
  rw [IsGeneratedBy.iff_le_generatedBy, generatedBy_tests_eq_compactlyGenerated]
  exact ⟨fun h => ⟨h⟩, fun h => h.le_compactlyGenerated⟩

instance (X : Type v) [TopologicalSpace X] [IsGeneratedBy tests.{u} X] :
    UCompactlyGeneratedSpace.{u} X :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace X).1 inferInstance

theorem isGeneratedBy_of_uCompactlyGeneratedSpace (X : Type v) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] : IsGeneratedBy tests.{u} X :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace X).2 inferInstance

end StableAdams.ArithmeticFractureSquare.CompactTest
