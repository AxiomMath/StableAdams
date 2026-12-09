module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive boundary onto fixed stable classes

The actual positive cylinder boundary identifies degree one with the Adams-fixed
subgroup of degree zero when the source degree-one group vanishes.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.MappingTorusLoopClass
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The additive subgroup fixed by the specified degree-zero stable map. -/
def fixedStableZero (E : Spectrum.{u}) (f : E ⟶ E) :
    AddSubgroup (E.stableHomotopyGroup 0) :=
  (stableHomotopyGroupMap f 0).hom.eqLocus (AddMonoidHom.id _)

/-- Membership in the fixed subgroup is the literal stable-map equation. -/
theorem mem_fixedStableZero (E : Spectrum.{u}) (f : E ⟶ E)
    (a : E.stableHomotopyGroup 0) :
    a ∈ fixedStableZero E f ↔ stableHomotopyGroupMap f 0 a = a := Iff.rfl

/-- The actual positive boundary with its proved fixed-subgroup codomain. -/
def fixedPositiveBoundary (E : Spectrum.{u}) (f : E ⟶ E) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1 →+ fixedStableZero E f :=
  (positiveBoundary E f).hom.codRestrict (fixedStableZero E f)
    (positiveBoundary_fixed E f)

/-- Forgetting fixedness recovers the actual positive boundary, not a chosen replacement. -/
theorem fixedPositiveBoundary_val (E : Spectrum.{u}) (f : E ⟶ E)
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    (fixedPositiveBoundary E f t : E.stableHomotopyGroup 0) =
      positiveBoundary E f t := rfl

/-- Mayer–Vietoris supplies every fixed stable class as an actual positive boundary. -/
theorem fixedPositiveBoundary_surjective (E : Spectrum.{u}) (f : E ⟶ E) :
    Function.Surjective (fixedPositiveBoundary E f) := by
  intro a
  obtain ⟨t, ht⟩ := (positiveBoundary_range_fixed E f a).mpr a.property
  exact ⟨t, Subtype.ext ht⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
