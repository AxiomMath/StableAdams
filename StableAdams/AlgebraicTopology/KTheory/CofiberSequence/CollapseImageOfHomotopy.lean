module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
public import StableAdams.Topology.Homotopy.MappingCone.Collapse
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionHomotopyExtension
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionDescent
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A base projection homotopy gives a suspension-collapse K₀ preimage

The closed-cofibration HEP extends a base projection homotopy over the whole
mapping cone. At its base-constant endpoint, the projection descends to the
suspension. Compactness makes the two cone projection K₀ classes equal.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A base projection homotopy from the restriction of a cone projection to
a base-constant endpoint puts its genuine projection-cycle K₀ class in the
image of suspension-collapse pullback. -/
theorem projection_toKZero_in_collapse_image_of_baseHomotopy {n : ℕ}
    (f : C(X, Y)) [CompactSpace X] [CompactSpace Y] [Nonempty X]
    (P : ProjectionFamily (Space f) (Fin n))
    (H : ProjectionFamily (Y × unitInterval) (Fin n))
    (hzero : H.timeSlice 0 = ProjectionFamily.pullback (base f) P)
    (hone : ∀ y y' : Y, H (y, 1) = H (y', 1)) :
    ∃ Q : ProjectionFamily (Suspension X) (Fin n),
      P.toKZero = KZeroSpace.map (collapse f) Q.toKZero := by
  obtain ⟨G, hGzero, hGbase⟩ :=
    exists_projectionHomotopy_extension f P H hzero
  have hbase : ∀ y y' : Y,
      G.timeSlice 1 (base f y) = G.timeSlice 1 (base f y') := by
    intro y y'
    have ht := hGbase 1
    have hy := congrArg (fun A : ProjectionFamily Y (Fin n) => A y) ht
    have hy' := congrArg (fun A : ProjectionFamily Y (Fin n) => A y') ht
    change G.timeSlice 1 (base f y) = H (y, 1) at hy
    change G.timeSlice 1 (base f y') = H (y', 1) at hy'
    exact hy.trans ((hone y y').trans hy'.symm)
  obtain ⟨Q, hQ⟩ :=
    projectionFamily_descend_of_base_constant f (G.timeSlice 1) hbase
  letI : CompactSpace (Space f) := compactSpace f
  refine ⟨Q, ?_⟩
  calc
    P.toKZero = (G.timeSlice 0).toKZero := by rw [hGzero]
    _ = (G.timeSlice 1).toKZero := G.toKZero_timeSlice_zero_eq_one
    _ = (ProjectionFamily.pullback (collapse f) Q).toKZero := by rw [hQ]
    _ = KZeroSpace.map (collapse f) Q.toKZero :=
      ProjectionFamily.toKZero_pullback (collapse f) Q

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
