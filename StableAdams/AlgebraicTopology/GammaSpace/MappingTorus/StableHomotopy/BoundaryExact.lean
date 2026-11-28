module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.Naturality
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryRange
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exact stable segment for the actual parallel cylinder

The positive boundary kernel is the image of the literal base inclusion. The
base-inclusion kernel is the image of the specified Adams difference map.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The two actual interval endpoints induce the same stable-group map. -/
theorem stable_interval_endpoints (E : Spectrum.{u}) (q : ℤ) :
    stableHomotopyGroupMap (tensorEndpoint E 0) q = stableHomotopyGroupMap (tensorEndpoint E 1) q := by
  have := projection_weak E q
  apply (cancel_mono (stableHomotopyGroupMap (intervalProjection E) q)).mp
  rw [← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, endpoint_projection,
    endpoint_projection]

/-- The stable homotopy leg is the literal base leg after the actual interval projection. -/
theorem stable_cylinder_homotopy (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (x : (tensor E interval).stableHomotopyGroup q) :
    stableHomotopyGroupMap (homotopy (𝟙 E) f) q x =
      stableHomotopyGroupMap (base (𝟙 E) f) q (stableHomotopyGroupMap (intervalProjection E) q x) := by
  have := projection_weak E q
  have hx : stableHomotopyGroupMap (tensorEndpoint E 0) q
      (stableHomotopyGroupMap (intervalProjection E) q x) = x := by
    apply (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap (intervalProjection E) q)).1
    rw [endpoint_projection_group]
  rw [← hx, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, endpoint_zero,
    Category.id_comp, endpoint_projection_group]

/-- The actual Mayer–Vietoris middle map sums projected interval and base classes. -/
theorem cylinder_psi (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (x : (tensor E interval).stableHomotopyGroup q) (a : E.stableHomotopyGroup q) :
    psiSeq (base (𝟙 E) f) (homotopy (𝟙 E) f) q (x, a) =
      stableHomotopyGroupMap (base (𝟙 E) f) q (stableHomotopyGroupMap (intervalProjection E) q x + a) := by
  change stableHomotopyGroupMap (homotopy (𝟙 E) f) q x + stableHomotopyGroupMap (base (𝟙 E) f) q a = _
  rw [stable_cylinder_homotopy, map_add]

/-- Exactness at degree one: no vanishing premise hides the image of the actual base inclusion. -/
theorem base_positiveBoundary_exact (E : Spectrum.{u}) (f : E ⟶ E) :
    Function.Exact (stableHomotopyGroupMap (base (𝟙 E) f) 1) (positiveBoundary E f) := by
  intro t
  rw [positiveBoundary_zero_iff_delta]
  have he := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) 1).2.1 t
  change cylinderDelta E f t = 0 ↔ _ at he
  rw [he]
  constructor
  · rintro ⟨⟨x, a⟩, ht⟩
    exact ⟨stableHomotopyGroupMap (intervalProjection E) 1 x + a, (cylinder_psi E f 1 x a).symm.trans ht⟩
  · rintro ⟨a, ha⟩
    refine ⟨(0, a), ?_⟩
    rw [cylinder_psi, map_zero, zero_add]
    exact ha

/-- The original Adams difference is annihilated by the literal cylinder base inclusion. -/
theorem cylinder_base_difference (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (a : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (base (𝟙 E) f) q (a - stableHomotopyGroupMap f q a) = 0 := by
  have he := ConcreteCategory.congr_hom (stable_interval_endpoints E q) a
  have h0 := congrArg (fun x => stableHomotopyGroupMap (homotopy (𝟙 E) f) q x) he
  change (stableHomotopyGroupMap (tensorEndpoint E 0) q ≫ stableHomotopyGroupMap (homotopy (𝟙 E) f) q) a =
    (stableHomotopyGroupMap (tensorEndpoint E 1) q ≫ stableHomotopyGroupMap (homotopy (𝟙 E) f) q) a at h0
  rw [← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, endpoint_zero, endpoint_one,
    Category.id_comp, stableHomotopyGroupMap_comp] at h0
  rw [map_sub, h0]
  exact sub_self _

/-- Every base-kernel class is an actual Adams difference, in every stable degree. -/
theorem cylinder_base_kernel (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (a : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (base (𝟙 E) f) q a = 0 ↔
      ∃ b : E.stableHomotopyGroup q, b - stableHomotopyGroupMap f q b = a := by
  constructor
  · intro ha
    have he := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) q).1 (0, a)
    have hp : psiSeq (base (𝟙 E) f) (homotopy (𝟙 E) f) q (0, a) = 0 := by
      rw [cylinder_psi, map_zero, zero_add, ha]
    obtain ⟨z, hz⟩ := he.mp hp
    obtain ⟨⟨b, c⟩, rfl⟩ := (wedgeClass_bijective E q).2 z
    have hfirst := congrArg (fun x => stableHomotopyGroupMap (intervalProjection E) q x.1) hz
    change stableHomotopyGroupMap (intervalProjection E) q
      (stableHomotopyGroupMap (endpoints E) q (wedgeClass E q b c)) = stableHomotopyGroupMap (intervalProjection E) q 0 at hfirst
    rw [endpoint_wedge_projection, map_zero] at hfirst
    have hb : b = -c := eq_neg_of_add_eq_zero_left hfirst
    have hsecond := congrArg Prod.snd hz
    change -(stableHomotopyGroupMap (coprod.desc (𝟙 E) f) q (wedgeClass E q b c)) = a at hsecond
    rw [desc_wedge, hb, neg_add, neg_neg] at hsecond
    exact ⟨c, by simpa only [sub_eq_add_neg] using hsecond⟩
  · rintro ⟨b, rfl⟩
    exact cylinder_base_difference E f q b

/-- The actual positive-boundary kernel is the actual degree-one base image. -/
theorem positiveBoundary_kernel_base (E : Spectrum.{u}) (f : E ⟶ E)
    (t : (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1) :
    positiveBoundary E f t = 0 ↔
      ∃ a : E.stableHomotopyGroup 1, stableHomotopyGroupMap (base (𝟙 E) f) 1 a = t :=
  base_positiveBoundary_exact E f t

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
