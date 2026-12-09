module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.MayerVietoris
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed classes in the actual positive cylinder boundary

The Mayer–Vietoris boundary has signed endpoint coordinates precisely on the
Adams-fixed degree-zero subgroup; global identity action is not required.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerBoundary StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable (E : Spectrum.{u}) (f : E ⟶ E)

/-- A signed diagonal is in the actual endpoint-map kernel exactly when its class is fixed. -/
theorem positiveCylinder_signed_kernel_iff (a : E.stableHomotopyGroup 0) :
    phiSeq (endpoints E) (coprod.desc (𝟙 E) f) 0 (wedgeClass E 0 (-a) a) = 0 ↔
      stableHomotopyGroupMap f 0 a = a := by
  constructor
  · intro hz
    have hs := congrArg Prod.snd hz
    change -(stableHomotopyGroupMap (coprod.desc (𝟙 E) f) 0 (wedgeClass E 0 (-a) a)) = 0 at hs
    rw [desc_wedge, neg_eq_zero] at hs
    exact (neg_add_eq_zero.mp hs).symm
  · intro hf
    apply Prod.ext
    · change stableHomotopyGroupMap (endpoints E) 0 (wedgeClass E 0 (-a) a) = 0
      have : IsIso (stableHomotopyGroupMap (intervalProjection E) 0) := projection_weak E 0
      apply (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap (intervalProjection E) 0)).1
      rw [endpoint_wedge_projection, map_zero, neg_add_cancel]
    · change -(stableHomotopyGroupMap (coprod.desc (𝟙 E) f) 0 (wedgeClass E 0 (-a) a)) = 0
      rw [desc_wedge, hf, neg_add_cancel, neg_zero]

/-- The whole endpoint-map kernel consists of signed diagonals of fixed classes. -/
theorem positiveCylinder_kernel_fixed_iff (z : (E ⨿ E).stableHomotopyGroup 0) :
    phiSeq (endpoints E) (coprod.desc (𝟙 E) f) 0 z = 0 ↔
      ∃ a : E.stableHomotopyGroup 0,
        z = wedgeClass E 0 (-a) a ∧ stableHomotopyGroupMap f 0 a = a := by
  constructor
  · intro hz
    have he : stableHomotopyGroupMap (endpoints E) 0 z = 0 := congrArg Prod.fst hz
    obtain ⟨a, ha⟩ := (endpoints_kernel E z).mp he
    refine ⟨a, ha, ?_⟩
    exact (positiveCylinder_signed_kernel_iff E f a).mp (ha ▸ hz)
  · rintro ⟨a, rfl, hf⟩
    exact (positiveCylinder_signed_kernel_iff E f a).mpr hf

/-- The actual Mayer–Vietoris boundary range is the fixed signed diagonal, without global identity action. -/
theorem positiveCylinder_delta_range_fixed (z : (E ⨿ E).stableHomotopyGroup 0) :
    (∃ t, cylinderDelta E f t = z) ↔
      ∃ a : E.stableHomotopyGroup 0,
        z = wedgeClass E 0 (-a) a ∧ stableHomotopyGroupMap f 0 a = a := by
  have he := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) 1).2.2.1 z
  exact he.symm.trans (positiveCylinder_kernel_fixed_iff E f z)

/-- Every actual cylinder boundary has signed coordinates at a fixed class. -/
theorem positiveCylinder_delta_fixed_coordinates
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    ∃ a : E.stableHomotopyGroup 0,
      cylinderDelta E f t = wedgeClass E 0 (-a) a ∧ stableHomotopyGroupMap f 0 a = a :=
  (positiveCylinder_delta_range_fixed E f _).mp ⟨t, rfl⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
