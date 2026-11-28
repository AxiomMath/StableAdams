module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Sphere.EuclideanSphereRankKernel
public import StableAdams.Topology.Sphere.CubeQuotient.EuclideanSphere
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
open StableAdams.ProjectionModelKZero StableAdams.BottProductSplitting
open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
open scoped unitInterval

namespace StableAdams.SphereBottPeriodicity

def cubeTargetSphere (m : ℕ) : CSph (m + 2) ≃ₜ Sphere (m + 2) :=
  (cubeSphere (m + 2) (by omega)).trans
    (rotateToBasepointHomeomorph (spherePoint (m + 2))
      (sphereBottSmashSphere m (spherePoint m) OnePoint.infty))

def cubeBottStep (m : ℕ) (hm : 0 < m) : redK (CSph m) ≃+ redK (CSph (m + 2)) :=
  (redHomeomorph (cubeSphere m hm)).symm.trans
    ((nativeSphereStep m hm).trans (redHomeomorph (cubeTargetSphere m)))

theorem cubeBottStep_apply (m : ℕ) (hm : 0 < m) (z : redK (CSph m)) :
    cubeBottStep m hm z = redHomeomorph (cubeTargetSphere m)
      (nativeSphereStep m hm ((redHomeomorph (cubeSphere m hm)).symm z)) := rfl

end StableAdams.SphereBottPeriodicity
