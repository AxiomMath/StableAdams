module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DegreeOneExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cyclic lifts in the actual cylinder extension

A chosen degree-one class lifts its cyclic fixed-boundary image. Together with
all actual base classes, it parametrizes precisely the inverse image of that subgroup.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.MappingTorusLoopClass
noncomputable section
universe u
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable (E : Spectrum.{u}) (f : E ⟶ E)
local notation "C" => parallelCylinder (𝟙 E) f
local notation "A" => E.stableHomotopyGroup 1 ⧸ (stableDifference E f 1).range
local notation "b" => fixedPositiveBoundary E f
local notation "j" => cylinderCokernelInclusion E f 1
/-- The actual cokernel inclusion and the integer multiples of a chosen cylinder class. -/
def cylinderCyclicLift (t₀ : (C).stableHomotopyGroup 1) : A × ℤ →+ (C).stableHomotopyGroup 1 :=
  (j).coprod (zmultiplesHom _ t₀)

variable (t₀ : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1)

/-- The cyclic lift is the sum of the literal base class and the chosen trace multiple. -/
theorem cylinderCyclicLift_apply (a : A) (n : ℤ) :
    cylinderCyclicLift E f t₀ (a,n) = j a + n • t₀ := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
