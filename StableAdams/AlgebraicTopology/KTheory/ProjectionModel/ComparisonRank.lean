module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.PointRank
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.Comparison
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ProjectionKZeroComparison
open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

namespace StableAdams.ProjectionModelKZero

local notation "DKSpace" => StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]

theorem theta_rank (x₀ x : X) (a : DKSpace X) :
    rankKS (theta x₀ a) x = KTheory.KZeroSpace.pointRank x a := by
  have he : (Pi.evalAddMonoidHom (fun _ : X => ℤ) x).comp (rankKS.comp (theta x₀)) = KTheory.KZeroSpace.pointRank x := by
    apply KTheory.KZero.hom_ext
    intro c
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
      theta_mk, rankKS_of, KTheory.KZeroSpace.pointRank_mk]
    change ((matrixFamily c x₀).rank : ℤ) = _
    rw [rank_constant c x₀ x]
    rfl
  exact DFunLike.congr_fun he a

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]

end StableAdams.ProjectionModelKZero
