module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.GluedHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.SphereMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv

variable {R : Spectrum.{u}} (f : R ⟶ R) (x : (R.E 0).obj (op ⦋0⦌))
  (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x)

def intervalFamily :
    tensor StableAdams.FreeSequentialSpectra.sphere interval ⟶ parallelCylinder (𝟙 R) f :=
  tensorMapLeft (sphereMap x) interval ≫ homotopy (𝟙 R) f

def closingFamily :
    tensor StableAdams.FreeSequentialSpectra.sphere interval ⟶ parallelCylinder (𝟙 R) f :=
  sphereEdgeHomotopy c ≫ base (𝟙 R) f

theorem intervalFamily_zero :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 0 ≫ intervalFamily f x =
      sphereMap x ≫ base (𝟙 R) f := by
  rw [intervalFamily, ← Category.assoc, StableAdams.HomotopyCoequalizerCylinder.endpoint_naturality,
    Category.assoc, endpoint_zero, Category.id_comp]

theorem intervalFamily_one :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 1 ≫ intervalFamily f x =
      sphereMap x ≫ f ≫ base (𝟙 R) f := by
  rw [intervalFamily, ← Category.assoc, StableAdams.HomotopyCoequalizerCylinder.endpoint_naturality,
    Category.assoc, endpoint_one]

theorem closingFamily_zero :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 0 ≫ closingFamily f x c =
      sphereMap x ≫ f ≫ base (𝟙 R) f := by
  rw [closingFamily, ← Category.assoc, sphereEdgeHomotopy_zero, ← sphereMap_natural,
    Category.assoc]

theorem closingFamily_one :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 1 ≫ closingFamily f x c =
      sphereMap x ≫ base (𝟙 R) f := by
  rw [closingFamily, ← Category.assoc, sphereEdgeHomotopy_one]

def closedFamily :
    tensor StableAdams.FreeSequentialSpectra.sphere (shape (Equiv.swap 0 1)) ⟶
      parallelCylinder (𝟙 R) f :=
  gluedFamily (intervalFamily f x) (closingFamily f x c)
    ((intervalFamily_zero f x).trans (closingFamily_one f x c).symm)
    ((intervalFamily_one f x).trans (closingFamily_zero f x c).symm)

theorem closedFamily_first :
    tensorMapRight StableAdams.FreeSequentialSpectra.sphere (first (Equiv.swap 0 1)) ≫
      closedFamily f x c = intervalFamily f x :=
  first_gluedFamily _ _ _ _

theorem closedFamily_second :
    tensorMapRight StableAdams.FreeSequentialSpectra.sphere (second (Equiv.swap 0 1)) ≫
      closedFamily f x c = closingFamily f x c :=
  second_gluedFamily _ _ _ _

theorem intervalFamily_collapse :
    intervalFamily f x ≫ collapse (𝟙 R) f =
      tensorMapLeft (sphereMap x) interval ≫ positiveInterval R := by
  rw [intervalFamily, Category.assoc, homotopy_collapse]

theorem closingFamily_collapse :
    closingFamily f x c ≫ collapse (𝟙 R) f =
      toZero (tensor StableAdams.FreeSequentialSpectra.sphere interval) ≫ fromZero (suspension R) := by
  rw [closingFamily, Category.assoc, base_collapse, ← Category.assoc,
    toZero_ext (sphereEdgeHomotopy c ≫ toZero R)]

end StableAdams.MappingTorusLoopClass
