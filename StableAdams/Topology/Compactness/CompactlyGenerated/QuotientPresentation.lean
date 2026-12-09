module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of compactly generated spaces with locally compact Hausdorff spaces

If `X` is
compactly generated and `Y` is locally compact Hausdorff, the ordinary product `X × Y` is
compactly generated, so it is the k-product. The proof presents `X` as the quotient of the disjoint
union of the compact Hausdorff spaces mapping to it; the product of that quotient map with the
identity of the locally compact space `Y` is again a quotient map, and the disjoint union of the
locally compact Hausdorff spaces `K × Y` is compactly generated.
-/

open Topology

namespace StableAdams.AlgebraicPermutativeCategories

universe u

/-- The canonical quotient presentation of a compactly generated space. -/
abbrev CGPres (X : Type u) [TopologicalSpace X] : Type (u + 1) := Σ i : (S : CompHaus.{u}) × C(S, X), i.1

/-- Its quotient map. -/
def cgPresMap (X : Type u) [TopologicalSpace X] : CGPres X → X := fun p => p.1.2 p.2

lemma continuous_cgPresMap (X : Type u) [TopologicalSpace X] : Continuous (cgPresMap X) :=
  continuous_sigma fun i => i.2.continuous

lemma isQuotientMap_cgPresMap (X : Type u) [t : TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] :
    IsQuotientMap (cgPresMap X) := by
  refine { eq_coinduced := eq_compactlyGenerated, surjective := fun x => ?_ }
  let S : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  exact ⟨⟨⟨S, ContinuousMap.const S x⟩, PUnit.unit⟩, rfl⟩

/-- The product of a
compactly generated space with a locally compact Hausdorff space is compactly generated. -/
theorem compactlyGenerated_prod {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} X] [LocallyCompactSpace Y] [T2Space Y] :
    UCompactlyGeneratedSpace.{u} (X × Y) := by
  have hq := isQuotientMap_cgPresMap X
  let Pm : CGPres X × Y → X × Y := Prod.map (cgPresMap X) id
  have hPm : Continuous Pm := (continuous_cgPresMap X).prodMap continuous_id
  have heq : (instTopologicalSpaceProd : TopologicalSpace (X × Y)) = TopologicalSpace.coinduced Pm inferInstance := by
    apply le_antisymm
    · have : Continuous[instTopologicalSpaceProd, TopologicalSpace.coinduced Pm inferInstance] (fun p : X × Y => p) := by
        exact @Topology.IsQuotientMap.continuous_lift_prod_left (CGPres X) X Y (X × Y) _ _ _
          (TopologicalSpace.coinduced Pm inferInstance) _ (cgPresMap X) hq (fun p => p)
          (continuous_coinduced_rng (f := Pm))
      rw [continuous_iff_coinduced_le] at this
      exact this
    · exact continuous_iff_coinduced_le.1 hPm
  have hP : UCompactlyGeneratedSpace.{u} (CGPres X × Y) := by
    have : ∀ i : (S : CompHaus.{u}) × C(S, X), UCompactlyGeneratedSpace.{u} (i.1 × Y) := fun i => inferInstance
    let e := Homeomorph.sigmaProdDistrib (X := fun i : (S : CompHaus.{u}) × C(S, X) => (i.1 : Type u)) (Y := Y)
    exact uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.coinduced_eq.symm
  exact uCompactlyGeneratedSpace_of_coinduced hPm heq

end StableAdams.AlgebraicPermutativeCategories
