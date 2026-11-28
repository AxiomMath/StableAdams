module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# Products of compactly generated spaces with locally compact Hausdorff spaces
-/

open Topology

universe u

namespace StableAdams.ArithmeticFractureSquare

variable {X T : Type u} [TopologicalSpace X] [TopologicalSpace T]

/-- The compact-test evaluation `Σ_{(K,g)} K → X`. -/
def testEval (X : Type u) [TopologicalSpace X] :
    (Σ i : (S : CompHaus.{u}) × C(S, X), i.fst) → X := fun ⟨⟨_, g⟩, s⟩ => g s

theorem testEval_surjective : Function.Surjective (testEval X) := fun x =>
  ⟨⟨⟨CompHaus.of PUnit, ContinuousMap.const _ x⟩, PUnit.unit⟩, rfl⟩

theorem isQuotientMap_testEval [CompactlyGeneratedSpace X] : IsQuotientMap (testEval X) := by
  refine ⟨⟨?_⟩, testEval_surjective⟩
  exact eq_compactlyGenerated

/-- `k-space-locally-compact-product-topology`: `X × T` is compactly generated when `X` is
compactly generated and `T` is locally compact Hausdorff; no separation hypothesis on `X`. -/
theorem compactlyGeneratedSpace_prod [CompactlyGeneratedSpace X] [LocallyCompactSpace T]
    [T2Space T] : CompactlyGeneratedSpace (X × T) := by
  have hq := isQuotientMap_prodMap_id (T := T) (isQuotientMap_testEval (X := X))
  let d : (Σ i : (S : CompHaus.{u}) × C(S, X), i.fst) × T ≃ₜ
      Σ i : (S : CompHaus.{u}) × C(S, X), i.fst × T := Homeomorph.sigmaProdDistrib
  have : UCompactlyGeneratedSpace.{u} (Σ i : (S : CompHaus.{u}) × C(S, X), i.fst × T) :=
    inferInstance
  have hE : UCompactlyGeneratedSpace.{u} ((Σ i : (S : CompHaus.{u}) × C(S, X), i.fst) × T) :=
    uCompactlyGeneratedSpace_of_coinduced d.symm.continuous d.symm.isQuotientMap.eq_coinduced
  exact uCompactlyGeneratedSpace_of_coinduced hq.continuous hq.eq_coinduced

end StableAdams.ArithmeticFractureSquare
