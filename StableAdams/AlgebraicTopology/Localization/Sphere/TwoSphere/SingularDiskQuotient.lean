module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.Basic
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.PointedSingularIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.ArithmeticFractureSquare.Serre (CubeSphere)
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ConnectiveComplexKTheory.SingularSmash

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private def sphereDiskIso : originalSphere.X.obj ≅ diskQ (1 + 1) :=
  TopCat.isoOfHomeo (X := originalSphere.X.obj) (Y := diskQ (1 + 1)) sphereDisk

private abbrev diskPoint : diskQ (1 + 1) :=
  quotPt (TopCat.disk.{0} (1 + 1)) (Set.range (TopCat.diskBoundaryInclusion.{0} (1 + 1)))

private theorem sphereDiskIso_point : sphereDiskIso.hom originalSphere.pt = diskPoint :=
  sphereDisk_point

private def pointedSphereDiskIso : sT originalSphere.X.obj originalSphere.pt ≅ sDiskQ 1 :=
  sTIso (P := originalSphere.X.obj) (Q := diskQ (1 + 1)) sphereDiskIso
    originalSphere.pt diskPoint sphereDiskIso_point

def singSphereDisk : singFunctor.obj originalSphere ≅ sDiskQ 1 :=
  (sTSing originalSphere).symm ≪≫ pointedSphereDiskIso

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
