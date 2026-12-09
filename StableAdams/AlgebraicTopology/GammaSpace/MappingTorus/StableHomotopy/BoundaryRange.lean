module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryOrientation
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.MayerVietorisBoundaryRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Actual positive boundary onto the fixed subgroup

The orientation comparison intertwines the actual Adams action. The positive
boundary therefore has precisely the fixed subgroup as its range.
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

variable (E : Spectrum.{u}) (f : E ⟶ E)

/-- The literal first endpoint coordinate of every actual cylinder boundary is fixed. -/
theorem positiveBoundary_ordered_fixed
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    stableHomotopyGroupMap f 0 ((boundaryOrientation E).inv (positiveBoundary E f t)) =
      (boundaryOrientation E).inv (positiveBoundary E f t) := by
  obtain ⟨a, ha, hf⟩ := positiveCylinder_delta_fixed_coordinates E f t
  have he := congrArg
    (fun z => stableHomotopyGroupMap (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) 0 z)
    ((positiveCylinder_ordered_coordinates E f t).symm.trans ha)
  rw [boundaryFirst_wedge, boundaryFirst_wedge] at he
  rw [he, map_neg, hf]

/-- Every actual positive boundary class is fixed by the specified Adams map. -/
theorem positiveBoundary_fixed
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    stableHomotopyGroupMap f 0 (positiveBoundary E f t) = positiveBoundary E f t := by
  apply (ConcreteCategory.bijective_of_isIso (boundaryOrientation E).inv).1
  have hn := ConcreteCategory.congr_hom (boundaryOrientation_inv_natural E f)
    (positiveBoundary E f t)
  change (boundaryOrientation E).inv (stableHomotopyGroupMap f 0 (positiveBoundary E f t)) =
    stableHomotopyGroupMap f 0 ((boundaryOrientation E).inv (positiveBoundary E f t)) at hn
  exact hn.trans (positiveBoundary_ordered_fixed E f t)

/-- The actual positive boundary range is exactly the fixed subgroup, without identity-action assumptions. -/
theorem positiveBoundary_range_fixed (a : E.stableHomotopyGroup 0) :
    (∃ t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1,
      positiveBoundary E f t = a) ↔ stableHomotopyGroupMap f 0 a = a := by
  constructor
  · rintro ⟨t, rfl⟩
    exact positiveBoundary_fixed E f t
  · intro hf
    let b := -((boundaryOrientation E).inv a)
    have hb : stableHomotopyGroupMap f 0 b = b := by
      have hn := ConcreteCategory.congr_hom (boundaryOrientation_inv_natural E f) a
      change (boundaryOrientation E).inv (stableHomotopyGroupMap f 0 a) =
        stableHomotopyGroupMap f 0 ((boundaryOrientation E).inv a) at hn
      rw [hf] at hn
      change stableHomotopyGroupMap f 0 (-((boundaryOrientation E).inv a)) =
        -((boundaryOrientation E).inv a)
      rw [map_neg, hn.symm]
    obtain ⟨t, ht⟩ := (positiveCylinder_delta_range_fixed E f _).mpr ⟨b, rfl, hb⟩
    refine ⟨t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (boundaryOrientation E).inv).1
    have he := congrArg
      (fun z => stableHomotopyGroupMap (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) 0 z)
      ((positiveCylinder_ordered_coordinates E f t).symm.trans ht)
    rw [boundaryFirst_wedge, boundaryFirst_wedge] at he
    simpa only [b, neg_neg] using he

/-- The actual endpoint boundary and positive boundary have exactly the same zero classes. -/
theorem positiveBoundary_zero_iff_delta
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    positiveBoundary E f t = 0 ↔ cylinderDelta E f t = 0 := by
  constructor
  · intro ht
    rw [positiveCylinder_ordered_coordinates, ht, map_zero, neg_zero, wedgeClass,
      map_zero, map_zero, add_zero]
  · intro ht
    have he := congrArg
      (fun z => stableHomotopyGroupMap (coprod.desc (𝟙 E) (toZero E ≫ fromZero E)) 0 z) ht
    rw [positiveCylinder_ordered_coordinates, boundaryFirst_wedge, map_zero] at he
    apply (ConcreteCategory.bijective_of_isIso (boundaryOrientation E).inv).1
    simpa only [map_zero] using he

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
