module

public import StableAdams.Topology.CWComplex.Skeleton.CellQuotientSphere
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
open StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

def originalSphere : PtCGWH.{0} := by
  letI : CompactSpace (CubeSphere 2) := Quot.compactSpace
  letI : UCompactlyGeneratedSpace.{0} (CubeSphere 2) :=
    uCompactlyGeneratedSpace_of_continuous_maps fun {Target} _ map test => by
      simpa only [ContinuousMap.coe_id, Function.comp_id] using
        test (CompHaus.of (CubeSphere 2)) (ContinuousMap.id (CubeSphere 2))
  exact PtCGWH.of (CubeSphere 2) StableAdams.ArithmeticFractureSquare.SuspensionSmash.isWeakHausdorff_of_t2Space
    (sphereBase 2)

theorem originalSphere_carrier : originalSphere.X.obj = TopCat.of (CubeSphere 2) := rfl

theorem originalSphere_point : originalSphere.pt = sphereBase 2 := rfl

def orderedPow : CubeSphere 2 ≃ₜ StableAdams.SectionedFibrationClassification.TopSp.powObj PtCGWH.circle.{0} (Fin 2) :=
  (cubeSphereCSph 2).trans (csphPow 1)

theorem orderedPow_sphereMk (coords : Cube 2) : orderedPow (sphereMk 2 coords) = cubeQ coords := by
  change csphPow 1 (qS 2 coords) = cubeQ coords
  exact csphPow_qS 1 coords

def sphereDisk : CubeSphere 2 ≃ₜ diskQ 2 := orderedPow.trans (diskQPow 1).symm

theorem sphereDisk_sphereMk (coords : Cube 2) :
    diskQPow 1 (sphereDisk (sphereMk 2 coords)) = cubeQ coords :=
  ((diskQPow 1).apply_symm_apply (orderedPow (sphereMk 2 coords))).trans (orderedPow_sphereMk coords)

theorem sphereDisk_point :
    sphereDisk (sphereBase 2) =
      quotPt (TopCat.disk.{0} 2) (Set.range (TopCat.diskBoundaryInclusion.{0} 2)) := by
  apply (diskQPow 1).injective
  exact (sphereDisk_sphereMk (cubeCorner 2)).trans
    (((cubeQ_eq_pt_iff (cubeCorner 2)).2 (cubeCorner_mem 2)).trans (diskQPow_pt 1).symm)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
