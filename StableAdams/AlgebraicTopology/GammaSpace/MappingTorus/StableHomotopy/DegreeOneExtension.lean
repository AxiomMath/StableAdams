module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DifferenceCokernel
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual degree-one cylinder extension

The Adams-difference cokernel embeds by the literal base inclusion. Its quotient
is the Adams-fixed subgroup under the actual positive boundary, without vanishing.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.MappingTorusLoopClass
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual base inclusion descended to its Adams-difference cokernel. -/
def cylinderCokernelInclusion (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    E.stableHomotopyGroup q ⧸ (stableDifference E f q).range →+
      (parallelCylinder (𝟙 E) f).stableHomotopyGroup q :=
  (stableHomotopyGroupMap (base (𝟙 E) f) q).hom.range.subtype.comp
    (cylinderCokernelEquiv E f q).toAddMonoidHom

/-- A representative is sent to its actual base class. -/
theorem cylinderCokernelInclusion_mk (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (a : E.stableHomotopyGroup q) :
    cylinderCokernelInclusion E f q
      (QuotientAddGroup.mk' (stableDifference E f q).range a) =
        stableHomotopyGroupMap (base (𝟙 E) f) q a := rfl

/-- The actual cokernel inclusion is injective in every stable degree. -/
theorem cylinderCokernelInclusion_injective (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    Function.Injective (cylinderCokernelInclusion E f q) :=
  Subtype.val_injective.comp (cylinderCokernelEquiv E f q).injective

/-- The exact extension uses the actual base cokernel and actual fixed-subgroup boundary. -/
theorem cylinderCokernelInclusion_exact (E : Spectrum.{u}) (f : E ⟶ E) :
    Function.Exact (cylinderCokernelInclusion E f 1) (fixedPositiveBoundary E f) := by
  intro t
  constructor
  · intro ht
    have hb : positiveBoundary E f t = 0 := congrArg Subtype.val ht
    obtain ⟨a, ha⟩ := (positiveBoundary_kernel_base E f t).mp hb
    exact ⟨QuotientAddGroup.mk' (stableDifference E f 1).range a, ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (stableDifference E f 1).range a
    apply Subtype.ext
    exact (base_positiveBoundary_exact E f
      (stableHomotopyGroupMap (base (𝟙 E) f) 1 b)).mpr ⟨b, rfl⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
