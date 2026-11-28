module

public import StableAdams.Topology.Sphere.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.Hurewicz

@[expose] public section

open StableAdams.SphereKTheory.EuclideanUnitSphere
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

theorem simplyConnectedSpace_sphere (k : ℕ) : SimplyConnectedSpace (Sphere (k + 2)) := by
  have hpc : PathConnectedSpace (Sphere (k + 2)) := by
    rw [← isPathConnected_iff_pathConnectedSpace]
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  refine SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun x => ?_
  exact Serre.sphere_homotopyGroup_subsingleton_below (n := k)
    (EuclideanSpace.basisFun (Fin (k + 3)) ℝ) x 1 (by omega)

end StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
