module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.FixedSubgroupEquiv
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Quotient identifications for the actual stable cylinder

The Adams-difference cokernel is the base image in each stable degree. In degree
one, quotienting by that image gives the actual fixed degree-zero subgroup.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.MappingTorusLoopClass StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Identity minus the specified stable endomorphism, in the stated degree. -/
def stableDifference (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    E.stableHomotopyGroup q →+ E.stableHomotopyGroup q :=
  AddMonoidHom.id _ - (stableHomotopyGroupMap f q).hom

/-- The Adams-difference image is exactly the kernel of the actual base map. -/
theorem stableDifference_range (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    (stableDifference E f q).range = (stableHomotopyGroupMap (base (𝟙 E) f) q).hom.ker := by
  ext a
  change (∃ b, b - stableHomotopyGroupMap f q b = a) ↔ stableHomotopyGroupMap (base (𝟙 E) f) q a = 0
  exact (cylinder_base_kernel E f q a).symm

/-- The difference cokernel is the actual base image, without a vanishing premise. -/
def cylinderCokernelEquiv (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    E.stableHomotopyGroup q ⧸ (stableDifference E f q).range ≃+
      (stableHomotopyGroupMap (base (𝟙 E) f) q).hom.range :=
  QuotientAddGroup.liftEquiv _
    (AddMonoidHom.rangeRestrict_surjective _)
    ((stableDifference_range E f q).trans (AddMonoidHom.ker_rangeRestrict _).symm)

/-- The quotient equivalence sends a representative to its literal cylinder base class. -/
theorem cylinderCokernelEquiv_mk (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (a : E.stableHomotopyGroup q) :
    (cylinderCokernelEquiv E f q
      (QuotientAddGroup.mk' (stableDifference E f q).range a) :
        (parallelCylinder (𝟙 E) f).stableHomotopyGroup q) =
      stableHomotopyGroupMap (base (𝟙 E) f) q a := rfl

/-- The degree-one base image is the kernel of the actual fixed-subgroup boundary. -/
theorem cylinder_base_range (E : Spectrum.{u}) (f : E ⟶ E) :
    (stableHomotopyGroupMap (base (𝟙 E) f) 1).hom.range = (fixedPositiveBoundary E f).ker := by
  ext t
  change (∃ a, stableHomotopyGroupMap (base (𝟙 E) f) 1 a = t) ↔ fixedPositiveBoundary E f t = 0
  rw [← positiveBoundary_kernel_base]
  constructor
  · intro ht
    exact Subtype.ext ht
  · intro ht
    exact congrArg Subtype.val ht

/-- The positive boundary identifies the quotient by the actual base image with fixed classes. -/
def boundaryBaseQuotientEquiv (E : Spectrum.{u}) (f : E ⟶ E) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1 ⧸
        (stableHomotopyGroupMap (base (𝟙 E) f) 1).hom.range ≃+ fixedStableZero E f :=
  QuotientAddGroup.liftEquiv _
    (fixedPositiveBoundary_surjective E f) (cylinder_base_range E f)

/-- The positive quotient equivalence is the actual positive boundary on representatives. -/
theorem boundaryBaseQuotientEquiv_mk (E : Spectrum.{u}) (f : E ⟶ E)
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    (boundaryBaseQuotientEquiv E f
      (QuotientAddGroup.mk' (stableHomotopyGroupMap (base (𝟙 E) f) 1).hom.range t) :
        E.stableHomotopyGroup 0) = positiveBoundary E f t := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
