module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProjectionHemisphere
public import Mathlib.LinearAlgebra.Matrix.Rank
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.ContractibleStable
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Stable finite-projection trivializations on the exact two-sphere hemispheres

The checked product-disk projection geometry identifies each exact closed
suspension hemisphere of the Euclidean two-sphere with the closed Euclidean
two-disk. Both hemispheres are therefore compact and contractible. Restricting
an arbitrary finite projection family on the sphere gives an actual stable
partial-isometry trivialization on either hemisphere.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere
open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- The exact Euclidean two-sphere and disk used by the Bott family. -/
abbrev SphereTwo : Type := StableAdams.SphereKTheory.SphereCohomology.Sphere 2
abbrev DiskTwo : Type := D 2

/-- The exact two closed hemispheres from the checked suspension geometry. -/
abbrev Upper : Type := upperTargetHemisphere 2 (by norm_num)
abbrev Lower : Type := lowerTargetHemisphere 2 (by norm_num)

private noncomputable def circlePoint : S 2 :=
  Classical.choice (TopologicalJoin.euclidean_unitSphere_nonempty 2 (by norm_num))

/-- A geometric homeomorphism from the literal two-disk to the upper closed
hemisphere of the exact Euclidean two-sphere. -/
def upperDiskHomeomorph : DiskTwo ≃ₜ Upper :=
  rightProjectionUpperHomeomorph 2 (by norm_num) circlePoint

/-- The symmetric homeomorphism onto the lower closed hemisphere. -/
def lowerDiskHomeomorph : DiskTwo ≃ₜ Lower :=
  leftProjectionLowerHomeomorph 2 (by norm_num) circlePoint

private instance : ContractibleSpace DiskTwo :=
  Metric.contractibleSpace_closedBall (by norm_num)

private instance : CompactSpace Upper := upperDiskHomeomorph.compactSpace
private instance : CompactSpace Lower := lowerDiskHomeomorph.compactSpace
private instance : ContractibleSpace Upper := upperDiskHomeomorph.symm.contractibleSpace
private instance : ContractibleSpace Lower := lowerDiskHomeomorph.symm.contractibleSpace

/-- The literal upper hemisphere inclusion into the exact two-sphere. -/
def upperInclusion : C(Upper, SphereTwo) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The literal lower hemisphere inclusion into the exact two-sphere. -/
def lowerInclusion : C(Lower, SphereTwo) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction of a finite complex projection family to the closed upper
hemisphere. -/
def upperRestriction {m : ℕ} (p : ProjectionFamily SphereTwo (Fin m)) :
    ProjectionFamily Upper (Fin m) :=
  ProjectionFamily.pullback upperInclusion p

/-- Restriction to the closed lower hemisphere. -/
def lowerRestriction {m : ℕ} (p : ProjectionFamily SphereTwo (Fin m)) :
    ProjectionFamily Lower (Fin m) :=
  ProjectionFamily.pullback lowerInclusion p

/-- Every finite projection family on the exact Euclidean two-sphere has an
actual stable full trivialization on its closed upper hemisphere. -/
theorem upperRestriction_stableProjectionIso_full {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (x : Upper) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso ((upperRestriction p).blockDirectSum (fullFamily Upper k))
        ((fullFamily Upper ((upperRestriction p) x).rank).blockDirectSum
          (fullFamily Upper k))) :=
  ContractibleStable.stableProjectionIso_full (upperRestriction p) x

/-- The analogous actual stable full trivialization on the closed lower
hemisphere. -/
theorem lowerRestriction_stableProjectionIso_full {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (x : Lower) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso ((lowerRestriction p).blockDirectSum (fullFamily Lower k))
        ((fullFamily Lower ((lowerRestriction p) x).rank).blockDirectSum
          (fullFamily Lower k))) :=
  ContractibleStable.stableProjectionIso_full (lowerRestriction p) x

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
