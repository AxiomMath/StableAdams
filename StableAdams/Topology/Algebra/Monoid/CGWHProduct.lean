module

public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Finite k-products of CGWH monoids

`KPi M` is the product `∀ i, M i` with the k-ification of the product topology, and
`KProd X Y` the k-ified binary product. Finite k-products of monoids with CGWH-continuous
multiplication have CGWH-continuous multiplication; for groups with continuous inversion,
inversion on the k-product is continuous.
-/

open TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

/-- The k-ified product of a family. -/
def KPi {ι : Type} (M : ι → Type u) : Type u := ∀ i, M i

/-- The k-ified binary product. -/
def KProd (X Y : Type u) : Type u := X × Y

section Pi

variable {ι : Type} (M : ι → Type u) [∀ i, TopologicalSpace (M i)]

instance : TopologicalSpace (KPi M) := @compactlyGenerated.{u} (∀ i, M i) inferInstance

instance : UCompactlyGeneratedSpace.{u} (KPi M) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (∀ i, M i)

instance [∀ i, Monoid (M i)] : Monoid (KPi M) := inferInstanceAs (Monoid (∀ i, M i))
instance [∀ i, Group (M i)] : Group (KPi M) := inferInstanceAs (Group (∀ i, M i))

variable {M}

lemma continuous_kpi_apply (i : ι) : Continuous fun x : KPi M => (show ∀ i, M i from x) i :=
  (continuous_apply i).comp (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (∀ i, M i))

lemma continuous_toKPi {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → KPi M) (hg : ∀ i, Continuous fun t => (show ∀ i, M i from g t) i) : Continuous g :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (∀ i, M i) g).1 (continuous_pi hg)

/-- Finite k-products of CGWH monoids are CGWH monoids. -/
theorem kContinuous_mul_kpi [∀ i, Monoid (M i)]
    (h : ∀ i, KContinuous₂ (fun a b : M i => a * b)) : KContinuous₂ (fun a b : KPi M => a * b) := by
  refine continuous_toKPi _ fun i => ?_
  have hp : Continuous fun p : KSpace (KPi M × KPi M) =>
      (show KSpace (M i × M i) from ((show ∀ i, M i from (show KPi M × KPi M from p).1) i,
        (show ∀ i, M i from (show KPi M × KPi M from p).2) i)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (M i × M i) _).1
      (((continuous_kpi_apply i).comp (continuous_fst.comp continuous_kspace_val)).prodMk
        ((continuous_kpi_apply i).comp (continuous_snd.comp continuous_kspace_val)))
  exact (h i).comp hp

end Pi

section Prod

variable (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (KProd X Y) := @compactlyGenerated.{u} (X × Y) inferInstance

instance : UCompactlyGeneratedSpace.{u} (KProd X Y) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (X × Y)

instance [Monoid X] [Monoid Y] : Monoid (KProd X Y) := inferInstanceAs (Monoid (X × Y))

variable {X Y}

lemma continuous_kprod_fst : Continuous fun p : KProd X Y => (show X × Y from p).1 :=
  continuous_fst.comp (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (X × Y))

lemma continuous_kprod_snd : Continuous fun p : KProd X Y => (show X × Y from p).2 :=
  continuous_snd.comp (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (X × Y))

/-- The k-product of two CGWH monoids is a CGWH monoid. -/
theorem kContinuous_mul_kprod [Monoid X] [Monoid Y] (hX : KContinuous₂ (fun a b : X => a * b))
    (hY : KContinuous₂ (fun a b : Y => a * b)) :
    KContinuous₂ (fun a b : KProd X Y => a * b) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × Y) _).1 (Continuous.prodMk ?_ ?_)
  · have hp : Continuous fun p : KSpace (KProd X Y × KProd X Y) =>
        (show KSpace (X × X) from ((show X × Y from (show KProd X Y × KProd X Y from p).1).1,
          (show X × Y from (show KProd X Y × KProd X Y from p).2).1)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × X) _).1
        ((continuous_kprod_fst.comp (continuous_fst.comp continuous_kspace_val)).prodMk
          (continuous_kprod_fst.comp (continuous_snd.comp continuous_kspace_val)))
    exact hX.comp hp
  · have hp : Continuous fun p : KSpace (KProd X Y × KProd X Y) =>
        (show KSpace (Y × Y) from ((show X × Y from (show KProd X Y × KProd X Y from p).1).2,
          (show X × Y from (show KProd X Y × KProd X Y from p).2).2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (Y × Y) _).1
        ((continuous_kprod_snd.comp (continuous_fst.comp continuous_kspace_val)).prodMk
          (continuous_kprod_snd.comp (continuous_snd.comp continuous_kspace_val)))
    exact hY.comp hp

end Prod

end StableAdams.SectionedFibrationClassification
