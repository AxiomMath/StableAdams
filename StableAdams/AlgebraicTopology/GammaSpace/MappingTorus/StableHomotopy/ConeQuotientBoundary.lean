module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Collapse
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.MayerVietoris
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.SuspensionPushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered positive boundary and endpoint coordinates

The endpoint-to-cone quotient square identifies the first endpoint coordinate
with the unflipped suspension inverse. Its comparison with the positive inverse
is retained explicitly.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerBoundary StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.HomotopyCoequalizerCylinder
open StableAdams.SequentialMappingCone.OrderedStableSuspension
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable (E : Spectrum.{u})

/-- The endpoint-zero projection kills endpoint one before the actual cone quotient. -/
theorem endpoints_tensorQuot :
    endpoints E ≫ tensorQuot E =
      coprod.desc (𝟙 E) (toZero E ≫ fromZero E) ≫ inclusion E := by
  apply coprod.hom_ext
  · simp only [endpoints, coprod.inl_desc_assoc, tensorEndpoint_zero_quot,
      Category.id_comp]
  · simp only [endpoints, coprod.inr_desc_assoc, tensorEndpoint_one_quot,
      Category.assoc]
    rw [fromZero_ext (fromZero E ≫ inclusion E)]

/-- The cone quotient is the actual suspension pushout with its monomorphic leg first. -/
theorem positiveConeQuotient_isPushout :
    IsPushout (toZero E) (inclusion E) (fromZero (suspension E)) (quotient E) :=
  (IsPushout.of_isColimit (suspensionPushoutIsColimit E)).flip

/-- The cone quotient boundary is the unflipped ordered suspension inverse. -/
theorem positiveConeQuotient_delta :
    deltaP (positiveConeQuotient_isPushout E) 1 = (sIso E 1).inv := by
  apply (cancel_epi (stableHomotopyGroupMap (doubleConeCollapse E) 1)).mp
  have hn := (sequentialStablePushoutMayerVietoris (doubleCone_isPushout E) 1).2.2.2.2
    (positiveConeQuotient_isPushout E) (𝟙 E) (𝟙 (cone E)) (toZero (cone E))
    (doubleConeCollapse E)
    (by simp)
    (by rw [Category.id_comp]; exact toZero_ext _)
    (left_collapse E)
    (by rw [Category.id_comp]; exact right_collapse E)
  rw [sIso_inv, IsIso.hom_inv_id_assoc]
  apply ConcreteCategory.hom_ext
  intro z
  have hz := hn.2.2 z
  rw [stableHomotopyGroupMap_id] at hz
  exact hz

/-- The suspension endpoint boundary has the unflipped inverse as its first coordinate. -/
theorem suspensionDelta_first_ordered (z : (suspension E).stableHomotopyGroup 1) :
    stableHomotopyGroupMap (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) 0
      (suspensionDelta E z) = (sIso E 1).inv z := by
  have hn := (sequentialStablePushoutMayerVietoris
    (StableAdams.SuspensionBoundaryPushout.suspensionBoundary_isPushout E).flip 1).2.2.2.2
    (positiveConeQuotient_isPushout E)
    (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) (tensorQuot E) (𝟙 Spectrum.zero)
    (𝟙 (suspension E))
    (endpoints_tensorQuot E)
    (by rw [Category.comp_id]; exact (toZero_ext _).symm)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id]; rfl)
  have hz := hn.2.2 z
  rw [stableHomotopyGroupMap_id, positiveConeQuotient_delta] at hz
  exact hz.symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
