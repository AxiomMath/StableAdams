module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedPermutative
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.BasepointFixed
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hausdorff coordinate spaces and pointed labels for `glTPC`

`t2_kification`: the k-ification of a Hausdorff space is Hausdorff. Hence the k-ified products
`KPi`, `KProd` and the value topology `UnitsV` of Hausdorff spaces are Hausdorff, as are the
coordinate and label spaces of `glTPC`. `pointedLabels_GL`: the labels of `glTPC` fix the
basepoints.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC Topology StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Hausdorffness of k-ified products and value units -/

theorem t2_kification (Y : Type) [t : TopologicalSpace Y] [T2Space Y] :
    @T2Space Y (TopologicalSpace.compactlyGenerated.{0} Y) :=
  @T2Space.of_injective_continuous Y Y (TopologicalSpace.compactlyGenerated.{0} Y) t _ id
    Function.injective_id (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Y)

instance {ι : Type} (M : ι → Type) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] :
    T2Space (KPi M) := t2_kification (∀ i, M i)

instance (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] :
    T2Space (KProd X Y) := t2_kification (X × Y)

instance (M : Type) [Monoid M] [TopologicalSpace M] [T2Space M] : T2Space (UnitsV M) :=
  @t2_kification Mˣ (TopologicalSpace.induced (Units.val : Mˣ → M) inferInstance)
    (@T2Space.of_injective_continuous Mˣ M (TopologicalSpace.induced (Units.val : Mˣ → M)
      inferInstance) _ _ Units.val Units.val_injective continuous_induced_dom)

/-! ### The matrix examples -/

instance (X Y : Type) [Group X] [Group Y] : Group (KProd X Y) := inferInstanceAs (Group (X × Y))

instance (i : ℕ) : Group (glTPC.G i) := inferInstanceAs (Group (MatrixUnits i))

instance (i : ℕ) : T2Space (glTPC.X i) := inferInstanceAs (T2Space (SphX i))
instance (i : ℕ) : T2Space (glTPC.G i) := inferInstanceAs (T2Space (MatrixUnits i))

theorem pointedLabels_GL : PointedLabels glTPC := fun _ g => actX_ptX g

variable (n : ℕ) (I : JJ n → ℕ)

variable (S : RigidSubset (Fin (n + 1)) 0)

end StableAdams.ConnectiveComplexKTheory.Graded
