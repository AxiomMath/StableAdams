module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientPresentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe changes of compact generation

Mathlib's
`CompactlyGeneratedSpace X` for `X : Type u` is `UCompactlyGeneratedSpace.{u} X`: the topology is
detected by compact Hausdorff test spaces in the universe `u`. Test spaces may always be raised to a
larger universe (through `ULift`), so compact generation for small test spaces implies it for
large ones. For Hausdorff spaces the notion is universe independent (it is compact coherence).
The product of a compactly generated space with a locally compact Hausdorff space in another
universe is compactly generated.
-/

open Topology

namespace StableAdams.AlgebraicPermutativeCategories

universe u v w

/-- Compact generation with test spaces in `u` implies it with test spaces in `max u v`. -/
theorem uCompactlyGeneratedSpace_raise (X : Type w) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] : UCompactlyGeneratedSpace.{max u v} X := by
  refine uCompactlyGeneratedSpace_of_isClosed fun s h => UCompactlyGeneratedSpace.isClosed.{u}
    fun S f => ?_
  let g : C(ULift.{v} S, X) := ⟨f ∘ ULift.down, f.continuous.comp continuous_uliftDown⟩
  exact (h (CompHaus.of (ULift.{v} S)) g).preimage continuous_uliftUp

/-- The product of a compactly generated space with a locally compact Hausdorff space, in
arbitrary universes, is compactly generated for test spaces in `max u v`. -/
theorem uCompactlyGeneratedSpace_prod {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} X] [LocallyCompactSpace Y] [T2Space Y] :
    UCompactlyGeneratedSpace.{max u v} (X × Y) := by
  have hq := isQuotientMap_cgPresMap X
  let Pm : CGPres X × Y → X × Y := Prod.map (cgPresMap X) id
  have hPm : Continuous Pm := (continuous_cgPresMap X).prodMap continuous_id
  have heq : (instTopologicalSpaceProd : TopologicalSpace (X × Y)) =
      TopologicalSpace.coinduced Pm inferInstance := by
    apply le_antisymm
    · have : Continuous[instTopologicalSpaceProd, TopologicalSpace.coinduced Pm inferInstance]
          (fun p : X × Y => p) := by
        exact @Topology.IsQuotientMap.continuous_lift_prod_left (CGPres X) X Y (X × Y) _ _ _
          (TopologicalSpace.coinduced Pm inferInstance) _ (cgPresMap X) hq (fun p => p)
          (continuous_coinduced_rng (f := Pm))
      rw [continuous_iff_coinduced_le] at this
      exact this
    · exact continuous_iff_coinduced_le.1 hPm
  have hP : UCompactlyGeneratedSpace.{max u v} (CGPres X × Y) := by
    have : ∀ i : (S : CompHaus.{u}) × C(S, X), UCompactlyGeneratedSpace.{max u v} (i.1 × Y) :=
      fun i => inferInstance
    let e := Homeomorph.sigmaProdDistrib
      (X := fun i : (S : CompHaus.{u}) × C(S, X) => (i.1 : Type u)) (Y := Y)
    exact uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.coinduced_eq.symm
  exact uCompactlyGeneratedSpace_of_coinduced hPm heq

end StableAdams.AlgebraicPermutativeCategories
