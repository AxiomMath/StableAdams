module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DegreeOneExtension
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.BoundaryExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable boundary in every degree of the literal cylinder

The base map is onto exactly when the preceding Adams difference is injective.
The corresponding cokernel equivalence retains the literal base inclusion.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
open StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual Mayer–Vietoris boundary of the identity-endpoint cylinder in degree `q`. -/
def cylinderStableBoundary (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup q ⟶
      (E ⨿ E).stableHomotopyGroup (q - 1) :=
  deltaP (cylinderIsPushout (𝟙 E) f) q

/-- The kernel of the actual boundary is precisely the image of the actual base map. -/
theorem cylinder_base_boundary_exact (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    Function.Exact (stableHomotopyGroupMap (base (𝟙 E) f) q) (cylinderStableBoundary E f q) := by
  intro t
  have he := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) q).2.1 t
  change cylinderStableBoundary E f q t = 0 ↔ _ at he
  rw [he]
  constructor
  · rintro ⟨⟨x, a⟩, ht⟩
    exact ⟨stableHomotopyGroupMap (intervalProjection E) q x + a,
      (cylinder_psi E f q x a).symm.trans ht⟩
  · rintro ⟨a, ha⟩
    refine ⟨(0, a), ?_⟩
    rw [cylinder_psi, map_zero, zero_add]
    exact ha

/-- In every degree, the endpoint-map kernel is the signed diagonal of fixed classes. -/
theorem cylinder_phi_kernel_fixed (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (z : (E ⨿ E).stableHomotopyGroup q) :
    phiSeq (endpoints E) (coprod.desc (𝟙 E) f) q z = 0 ↔
      ∃ a : E.stableHomotopyGroup q,
        z = wedgeClass E q (-a) a ∧ stableHomotopyGroupMap f q a = a := by
  constructor
  · intro hz
    obtain ⟨⟨b, a⟩, rfl⟩ := (wedgeClass_bijective E q).2 z
    have hfirst := congrArg (fun x => stableHomotopyGroupMap (intervalProjection E) q x.1) hz
    change stableHomotopyGroupMap (intervalProjection E) q
      (stableHomotopyGroupMap (endpoints E) q (wedgeClass E q b a)) =
        stableHomotopyGroupMap (intervalProjection E) q 0 at hfirst
    rw [endpoint_wedge_projection, map_zero] at hfirst
    have hb : b = -a := eq_neg_of_add_eq_zero_left hfirst
    have hsecond := congrArg Prod.snd hz
    change -(stableHomotopyGroupMap (coprod.desc (𝟙 E) f) q (wedgeClass E q b a)) = 0 at hsecond
    rw [desc_wedge, hb, neg_eq_zero] at hsecond
    exact ⟨a, congrArg (fun b => wedgeClass E q b a) hb,
      (neg_add_eq_zero.mp hsecond).symm⟩
  · rintro ⟨a, rfl, ha⟩
    apply Prod.ext
    · change stableHomotopyGroupMap (endpoints E) q (wedgeClass E q (-a) a) = 0
      have := projection_weak E q
      apply (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap (intervalProjection E) q)).1
      rw [endpoint_wedge_projection, map_zero, neg_add_cancel]
    · change -(stableHomotopyGroupMap (coprod.desc (𝟙 E) f) q (wedgeClass E q (-a) a)) = 0
      rw [desc_wedge, ha, neg_add_cancel, neg_zero]

/-- The boundary range is exactly the actual signed fixed diagonal in the preceding degree. -/
theorem cylinderStableBoundary_range (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (z : (E ⨿ E).stableHomotopyGroup (q - 1)) :
    (∃ t, cylinderStableBoundary E f q t = z) ↔
      ∃ a : E.stableHomotopyGroup (q - 1),
        z = wedgeClass E (q - 1) (-a) a ∧ stableHomotopyGroupMap f (q - 1) a = a := by
  have he := (sequentialStablePushoutMayerVietoris (cylinderIsPushout (𝟙 E) f) q).2.2.1 z
  exact he.symm.trans (cylinder_phi_kernel_fixed E f (q - 1) z)

/-- The base map is onto precisely when the preceding literal Adams difference is injective. -/
theorem cylinder_base_surjective_iff_difference (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    Function.Surjective (stableHomotopyGroupMap (base (𝟙 E) f) q) ↔
      Function.Injective (stableDifference E f (q - 1)) := by
  constructor
  · intro hs
    have hker : ∀ a, stableDifference E f (q - 1) a = 0 → a = 0 := by
      intro a ha
      have hf : stableHomotopyGroupMap f (q - 1) a = a := (sub_eq_zero.mp ha).symm
      obtain ⟨t, ht⟩ := (cylinderStableBoundary_range E f q _).mpr ⟨a, rfl, hf⟩
      obtain ⟨b, hb⟩ := hs t
      have hz := (cylinder_base_boundary_exact E f q t).mpr ⟨b, hb⟩
      have hw : wedgeClass E (q - 1) (-a) a = wedgeClass E (q - 1) 0 0 := by
        rw [← ht, hz, wedgeClass, map_zero, map_zero, add_zero]
      exact congrArg Prod.snd ((wedgeClass_bijective E (q - 1)).1
        (a₁ := (-a, a)) (a₂ := (0, 0)) hw)
    intro a b hab
    apply sub_eq_zero.mp
    apply hker (a - b)
    rw [map_sub, hab, sub_self]
  · intro hi t
    obtain ⟨a, ha, hf⟩ := (cylinderStableBoundary_range E f q _).mp ⟨t, rfl⟩
    have hd : stableDifference E f (q - 1) a = 0 := by
      change a - stableHomotopyGroupMap f (q - 1) a = 0
      rw [hf, sub_self]
    have haz : a = 0 := hi (hd.trans (map_zero _).symm)
    apply (cylinder_base_boundary_exact E f q t).mp
    rw [ha, haz, neg_zero, wedgeClass, map_zero, map_zero, add_zero]

/-- Preceding-degree vanishing makes the literal cylinder base map surjective. -/
theorem cylinder_base_surjective_of_subsingleton (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    [Subsingleton (E.stableHomotopyGroup (q - 1))] :
    Function.Surjective (stableHomotopyGroupMap (base (𝟙 E) f) q) :=
  (cylinder_base_surjective_iff_difference E f q).mpr
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The actual difference cokernel is the entire cylinder group under the exact injectivity condition. -/
def cylinderFullCokernelEquiv (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (hd : Function.Injective (stableDifference E f (q - 1))) :
    E.stableHomotopyGroup q ⧸ (stableDifference E f q).range ≃+
      (parallelCylinder (𝟙 E) f).stableHomotopyGroup q :=
  AddEquiv.ofBijective (cylinderCokernelInclusion E f q)
    ⟨cylinderCokernelInclusion_injective E f q, fun t => by
      obtain ⟨a, ha⟩ := (cylinder_base_surjective_iff_difference E f q).mpr hd t
      exact ⟨QuotientAddGroup.mk' (stableDifference E f q).range a, ha⟩⟩

/-- On quotient representatives, the whole-group equivalence is the literal base inclusion. -/
theorem cylinderFullCokernelEquiv_mk (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (hd : Function.Injective (stableDifference E f (q - 1))) (a : E.stableHomotopyGroup q) :
    cylinderFullCokernelEquiv E f q hd
      (QuotientAddGroup.mk' (stableDifference E f q).range a) =
        stableHomotopyGroupMap (base (𝟙 E) f) q a := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
