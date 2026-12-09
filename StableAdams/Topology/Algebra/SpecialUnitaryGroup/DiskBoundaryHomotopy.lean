module

public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.LoopDiskFactorization
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A disk boundary map is homotopic to its value at any chosen disk point

We use a contraction of the disk and its path connectedness to target the
specified boundary basepoint, not an arbitrary constant.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUContractibleBoundaryHomotopy

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnDiskFactorization

variable {X Y Z : Type*}
  [TopologicalSpace X] [ContractibleSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map from a contractible source is homotopic to its value
at any chosen point of that source. -/
theorem homotopic_const_at (f : C(X, Z)) (x₀ : X) :
    f.Homotopic (ContinuousMap.const X (f x₀)) := by
  obtain ⟨c, hc⟩ := id_nullhomotopic X
  have hfc : f.Homotopic (ContinuousMap.const X (f c)) := by
    simpa using (ContinuousMap.Homotopic.refl f).comp hc
  have hp : Joined (f c) (f x₀) :=
    (PathConnectedSpace.joined c x₀).map f.continuous
  have hconst :
      (ContinuousMap.const X (f c)).Homotopic
        (ContinuousMap.const X (f x₀)) :=
    ⟨hp.somePath.toHomotopyConst⟩
  exact hfc.trans hconst

/-- Restricting a contractible-space map along any boundary map gives
another map homotopic to the constant at the chosen point. -/
theorem boundary_homotopic_const_at (f : C(X, Z))
    (b : C(Y, X)) (x₀ : X) :
    (f.comp b).Homotopic (ContinuousMap.const Y (f x₀)) := by
  have h := (homotopic_const_at f x₀).comp
    (ContinuousMap.Homotopic.refl b)
  simpa using h

/-- In particular, the literal circle boundary of an SU disk family is
homotopic to its value at the selected circle point. -/
theorem suDiskBoundary_homotopic_at_circlePoint (n : ℕ)
    (V : C(DiskTwo, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))
    (z₀ : CircleOne) :
    (V.comp circleToDiskMap).Homotopic
      (ContinuousMap.const CircleOne (V (circleToDisk z₀))) := by
  letI : ContractibleSpace DiskTwo :=
    Metric.contractibleSpace_closedBall (by norm_num)
  exact boundary_homotopic_const_at V circleToDiskMap (circleToDisk z₀)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUContractibleBoundaryHomotopy
