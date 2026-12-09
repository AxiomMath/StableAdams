module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.WedgeClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.BoundaryInclusion
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.SuspensionPushout
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.HomotopyCoequalizerBoundary
open Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
 StableAdams.HomotopyCoequalizerCylinder StablePushoutMayerVietoris

def cylinderDelta (E : Spectrum.{u}) (f : E ⟶ E) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1 ⟶ (E ⨿ E).stableHomotopyGroup 0 :=
  deltaP (cylinderIsPushout (𝟙 E) f) 1

def suspensionDelta (E : Spectrum.{u}) :
    (suspension E).stableHomotopyGroup 1 ⟶ (E ⨿ E).stableHomotopyGroup 0 :=
  deltaP (StableAdams.SuspensionBoundaryPushout.suspensionBoundary_isPushout E).flip 1

theorem actual_delta_natural (E : Spectrum.{u}) (f : E ⟶ E)
    (z : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    suspensionDelta E (stableHomotopyGroupMap (collapse (𝟙 E) f) 1 z) = cylinderDelta E f z := by
  have h := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) 1).2.2.2.2
    (StableAdams.SuspensionBoundaryPushout.suspensionBoundary_isPushout E).flip
    (𝟙 (E ⨿ E)) (𝟙 (tensor E interval)) (toZero E) (collapse (𝟙 E) f)
    (by simp)
    (by rw [Category.id_comp]; exact toZero_ext _)
    (base_collapse (𝟙 E) f)
    (by rw [Category.id_comp]; exact homotopy_collapse (𝟙 E) f)
  have h' := h.2.2 z
  rw [stableHomotopyGroupMap_id] at h'
  exact h'

theorem suspensionDelta_range (E : Spectrum.{u})
    (z : (E ⨿ E).stableHomotopyGroup 0) :
    (∃ t, suspensionDelta E t = z) ↔
      ∃ a : E.stableHomotopyGroup 0, z = wedgeClass E 0 (-a) a := by
  have he := (sequentialStablePushoutMayerVietoris
    (StableAdams.SuspensionBoundaryPushout.suspensionBoundary_isPushout E).flip 1).2.2.1 z
  exact he.symm.trans ((suspension_phi_zero_iff E z).trans (endpoints_kernel E z))

end StableAdams.HomotopyCoequalizerBoundary
