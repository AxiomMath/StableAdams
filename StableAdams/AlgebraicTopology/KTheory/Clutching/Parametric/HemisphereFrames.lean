module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.ContractibleFactor
public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite projection isomorphisms over compact parameterized hemispheres

A projection family on `X × SphereTwo` restricts over either closed
hemisphere to a family isomorphic to its common equator slice over `X`.
The finite matrix size is unchanged.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- Product inclusion of the exact upper closed hemisphere. -/
def parametricUpperInclusion (X : Type*) [TopologicalSpace X] :
    C(X × Upper, X × SphereTwo) :=
  ⟨fun p => (p.1, upperInclusion p.2),
    continuous_fst.prodMk (upperInclusion.continuous.comp continuous_snd)⟩

/-- Product inclusion of the exact lower closed hemisphere. -/
def parametricLowerInclusion (X : Type*) [TopologicalSpace X] :
    C(X × Lower, X × SphereTwo) :=
  ⟨fun p => (p.1, lowerInclusion p.2),
    continuous_fst.prodMk (lowerInclusion.continuous.comp continuous_snd)⟩

/-- The shared parameterized equator slice of the sphere product. -/
def parametricEquatorSlice (X : Type*) [TopologicalSpace X]
    (z : Equator) : C(X, X × SphereTwo) :=
  ⟨fun x => (x, z.1), continuous_id.prodMk continuous_const⟩

/-- Every finite projection on a compact parameter space times the exact
sphere has an unstabilized upper hemisphere comparison with one shared
parameterized equator slice. -/
theorem nonempty_upperProjectionIso_equatorSlice
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    Nonempty (ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))) := by
  let : ContractibleSpace DiskTwo := Metric.contractibleSpace_closedBall (by norm_num)
  let : CompactSpace Upper := upperDiskHomeomorph.compactSpace
  let : ContractibleSpace Upper := upperDiskHomeomorph.symm.contractibleSpace
  have hslice :
      (Q.pullback (parametricUpperInclusion X)).timeSlice (equatorToUpper z) =
        Q.pullback (parametricEquatorSlice X z) := by
    apply ProjectionFamily.ext
    intro x
    rfl
  simpa only [hslice] using
    (ProjectionFamily.nonempty_projectionIso_pullback_timeSlice
      (Q.pullback (parametricUpperInclusion X)) (equatorToUpper z))

/-- The lower hemisphere has the same selected projection family over `X`
as its comparison target. -/
theorem nonempty_lowerProjectionIso_equatorSlice
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    Nonempty (ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) := by
  let : ContractibleSpace DiskTwo := Metric.contractibleSpace_closedBall (by norm_num)
  let : CompactSpace Lower := lowerDiskHomeomorph.compactSpace
  let : ContractibleSpace Lower := lowerDiskHomeomorph.symm.contractibleSpace
  have hslice :
      (Q.pullback (parametricLowerInclusion X)).timeSlice (equatorToLower z) =
        Q.pullback (parametricEquatorSlice X z) := by
    apply ProjectionFamily.ext
    intro x
    rfl
  simpa only [hslice] using
    (ProjectionFamily.nonempty_projectionIso_pullback_timeSlice
      (Q.pullback (parametricLowerInclusion X)) (equatorToLower z))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
