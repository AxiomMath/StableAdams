module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyRank
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableOfKZeroEq
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable triviality of finite projections on compact contractible spaces

The checked compact-source K₀ homotopy theorem makes the reduced class of a
projection vanish on a compact contractible base. Its finite pointwise rank
therefore determines its class. The checked full-stabilizer and rotation
constructions turn this equality into an actual continuous partial-isometry
trivialization and a finite projection homotopy. No cancellation is used.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ContractibleStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [ContractibleSpace X] {m : ℕ}

/-- Every finite projection family on a compact contractible base has the
K₀ class of a full trivial family of its pointwise rank. -/
theorem toKZero_eq_full (p : ProjectionFamily X (Fin m)) (x : X) :
    p.toKZero = (fullFamily X (p x).rank).toKZero := by
  have hred : KZeroSpace.reducedPart x p.toKZero = 0 :=
    ReducedKZeroSpace.eq_zero_of_contractible x _
  exact projectionFamily_toKZero_eq_full_of_reducedPart_eq_zero p x hred

/-- An actual continuous partial isometry stably trivializes an arbitrary
finite complex projection family over a compact contractible base. -/
theorem stableProjectionIso_full (p : ProjectionFamily X (Fin m)) (x : X) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso (p.blockDirectSum (fullFamily X k))
        ((fullFamily X (p x).rank).blockDirectSum (fullFamily X k))) :=
  stableProjectionIso_of_toKZero_eq p (fullFamily X (p x).rank)
    (toKZero_eq_full p x)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ContractibleStable
