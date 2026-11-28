module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.BoundaryInclusion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra

universe u
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

theorem base_strict {E F : Spectrum.{u}} (a b : E ⟶ F)
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) :
    Spectrum.IsStrictCofibration (base a b) :=
  (cofibrations Spectrum).of_isPushout (cylinderIsPushout a b) (endpoints_strict E hE)

theorem cylinder_strict_cofibrant {E F : Spectrum.{u}} (a b : E ⟶ F)
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E))
    (hF : Spectrum.IsStrictCofibration (Spectrum.fromZero F)) :
    Spectrum.IsStrictCofibration (Spectrum.fromZero (parallelCylinder a b)) := by
  have h := (cofibrations Spectrum).comp_mem _ _ hF (base_strict a b hE)
  rwa [Spectrum.fromZero_ext (Spectrum.fromZero F ≫ base a b)] at h

end StableAdams.SequentialDerivedCoequalizer
