module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.Naturality
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.MayerVietoris
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.ConeQuotientBoundary
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exact suspension orientation change

The two ordered suspension isomorphisms give an explicit degree-zero orientation
change, natural in actual spectrum maps. Endpoint coordinates retain this change.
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

/-- The actual change from the unflipped suspension convention to the positive convention. -/
def boundaryOrientation : E.stableHomotopyGroup 0 ≅ E.stableHomotopyGroup 0 :=
  sIso E 1 ≪≫ (Positive.sIso E 1).symm

/-- Orientation change intertwines the actual degree-zero stable maps. -/
theorem boundaryOrientation_natural {F : Spectrum.{u}} (h : E ⟶ F) :
    stableHomotopyGroupMap h 0 ≫ (boundaryOrientation F).hom =
      (boundaryOrientation E).hom ≫ stableHomotopyGroupMap h 0 := by
  unfold boundaryOrientation
  simp only [Iso.trans_hom, Iso.symm_hom]
  have hs := sIso_natural h 1
  change stableHomotopyGroupMap h 0 ≫ (sIso F 1).hom =
    (sIso E 1).hom ≫ stableHomotopyGroupMap (suspensionMap h) 1 at hs
  have hp := Positive.sIso_inv_natural h 1
  change stableHomotopyGroupMap (suspensionMap h) 1 ≫ (Positive.sIso F 1).inv =
    (Positive.sIso E 1).inv ≫ stableHomotopyGroupMap h 0 at hp
  rw [← Category.assoc, hs, Category.assoc, hp, ← Category.assoc]

/-- The inverse orientation change also intertwines the actual stable maps. -/
theorem boundaryOrientation_inv_natural {F : Spectrum.{u}} (h : E ⟶ F) :
    stableHomotopyGroupMap h 0 ≫ (boundaryOrientation F).inv =
      (boundaryOrientation E).inv ≫ stableHomotopyGroupMap h 0 := by
  apply (cancel_mono (boundaryOrientation F).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, boundaryOrientation_natural E h,
    Iso.inv_hom_id_assoc]

/-- The endpoint-zero projection of an actual wedge reads its first stable class. -/
theorem boundaryFirst_wedge (a b : E.stableHomotopyGroup 0) :
    stableHomotopyGroupMap (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) 0
      (wedgeClass E 0 a b) = a := by
  rw [desc_wedge, StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.stableHomotopyGroupMap_eq_zero_of_factor
    Spectrum.isZero_zero]
  change a + 0 = a
  exact add_zero a

/-- Signed endpoint coordinates use the unflipped ordered inverse, without a sign identification. -/
theorem suspensionDelta_ordered_coordinates (z : (suspension E).stableHomotopyGroup 1) :
    suspensionDelta E z =
      wedgeClass E 0 ((sIso E 1).inv z) (-((sIso E 1).inv z)) := by
  obtain ⟨a, ha⟩ := (suspensionDelta_range E _).mp ⟨z, rfl⟩
  have hf := suspensionDelta_first_ordered E z
  rw [ha, boundaryFirst_wedge] at hf
  rw [ha, ← hf, neg_neg]

/-- Positive suspension classes change orientation by the actual comparison isomorphism. -/
theorem boundaryOrientation_suspension (z : (suspension E).stableHomotopyGroup 1) :
    (boundaryOrientation E).hom ((sIso E 1).inv z) =
      (Positive.sIso E 1).inv z := by
  change ((sIso E 1).inv ≫ (sIso E 1).hom ≫ (Positive.sIso E 1).inv) z = _
  rw [Iso.inv_hom_id_assoc]

/-- The positive class recovers the unflipped coordinate via the actual inverse orientation change. -/
theorem boundaryOrientation_suspension_inv (z : (suspension E).stableHomotopyGroup 1) :
    (boundaryOrientation E).inv ((Positive.sIso E 1).inv z) =
      (sIso E 1).inv z := by
  rw [← boundaryOrientation_suspension E z,
    ← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

/-- Every actual cylinder boundary has the exact orientation-adjusted positive coordinates. -/
theorem positiveCylinder_ordered_coordinates (f : E ⟶ E)
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    cylinderDelta E f t =
      wedgeClass E 0 ((boundaryOrientation E).inv (positiveBoundary E f t))
        (-((boundaryOrientation E).inv (positiveBoundary E f t))) := by
  rw [← actual_delta_natural, suspensionDelta_ordered_coordinates]
  change wedgeClass E 0 _ _ = wedgeClass E 0
    ((boundaryOrientation E).inv ((Positive.sIso E 1).inv
      (stableHomotopyGroupMap (collapse (𝟙 E) f) 1 t)))
    (-((boundaryOrientation E).inv ((Positive.sIso E 1).inv
      (stableHomotopyGroupMap (collapse (𝟙 E) f) 1 t))))
  rw [boundaryOrientation_suspension_inv]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
