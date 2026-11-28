module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Binary
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.HomotopyCoequalizerBoundary
open Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
  StableAdams.HomotopyCoequalizerCylinder StablePushoutMayerVietoris StableHomotopyFiniteProducts

def wedgeClass (E : Spectrum.{u}) (q : ℤ)
    (a b : E.stableHomotopyGroup q) : (E ⨿ E).stableHomotopyGroup q :=
  stableHomotopyGroupMap coprod.inl q a + stableHomotopyGroupMap coprod.inr q b

theorem wedgeClass_bijective (E : Spectrum.{u}) (q : ℤ) :
    Function.Bijective (fun x : E.stableHomotopyGroup q × E.stableHomotopyGroup q =>
      wedgeClass E q x.1 x.2) :=
  bijective_stableHomotopyGroupMap_coprod (coprodIsCoprod E E) q

theorem endpoint_projection_group (E : Spectrum.{u}) (q : ℤ) (i : Fin 2)
    (a : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (intervalProjection E) q (stableHomotopyGroupMap (tensorEndpoint E i) q a) = a := by
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, endpoint_projection, stableHomotopyGroupMap_id]
  rfl

theorem endpoint_wedge_projection (E : Spectrum.{u}) (q : ℤ)
    (a b : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (intervalProjection E) q (stableHomotopyGroupMap (endpoints E) q (wedgeClass E q a b)) = a+b := by
  rw [wedgeClass, endpoints, stableHomotopyGroupMap_coprod_desc, map_add,
    endpoint_projection_group, endpoint_projection_group]

theorem desc_wedge (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ)
    (a b : E.stableHomotopyGroup q) :
    stableHomotopyGroupMap (coprod.desc (𝟙 E) f) q (wedgeClass E q a b) =
      a + stableHomotopyGroupMap f q b := by
  rw [wedgeClass, stableHomotopyGroupMap_coprod_desc, stableHomotopyGroupMap_id]
  rfl

theorem suspension_phi_zero_iff (E : Spectrum.{u})
    (z : (E ⨿ E).stableHomotopyGroup 0) :
    phiSeq (endpoints E) (toZero (E ⨿ E)) 0 z = 0 ↔
      stableHomotopyGroupMap (endpoints E) 0 z = 0 := by
  have : Subsingleton (Spectrum.zero.{u}.stableHomotopyGroup 0) :=
    subsingleton_stableHomotopyGroup_of_isZero Spectrum.isZero_zero 0
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h; exact Prod.ext h (Subsingleton.elim _ _)

theorem endpoints_kernel (E : Spectrum.{u}) (z : (E ⨿ E).stableHomotopyGroup 0) :
    stableHomotopyGroupMap (endpoints E) 0 z = 0 ↔
      ∃ a : E.stableHomotopyGroup 0, z = wedgeClass E 0 (-a) a := by
  have : IsIso (stableHomotopyGroupMap (intervalProjection E) 0) := projection_weak E 0
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩, h⟩ := (wedgeClass_bijective E 0).2 z
    change wedgeClass E 0 a b = z at h
    have hh : a+b=0 := by
      rw [← endpoint_wedge_projection, h, hz, map_zero]
    have hab : a = -b := eq_neg_of_add_eq_zero_left hh
    exact ⟨b, h.symm.trans (congrArg (fun t => wedgeClass E 0 t b) hab)⟩
  · rintro ⟨a,rfl⟩
    apply (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap (intervalProjection E) 0)).1
    rw [endpoint_wedge_projection, map_zero, neg_add_cancel]

end StableAdams.HomotopyCoequalizerBoundary
