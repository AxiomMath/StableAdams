module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Naturality
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive

open SequentialCone

def delta (E : Spectrum.{u}) (q : ℤ) :
    (doubleCone E).stableHomotopyGroup q ⟶ E.stableHomotopyGroup (q - 1) :=
  StablePushoutMayerVietoris.deltaP (doubleCone_isPushout E).flip q

theorem delta_bijective (E : Spectrum.{u}) (q : ℤ) : Function.Bijective (delta E q) := by
  have h := StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (doubleCone_isPushout E).flip q
  have hz : Subsingleton ((cone E).stableHomotopyGroup q) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero E q)
  have hz' : Subsingleton ((cone E).stableHomotopyGroup (q - 1)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero E (q - 1))
  constructor
  · intro x y hxy
    have h0 : delta E q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (h.2.1 (x - y)).1 h0
    have ze : z = 0 := Subsingleton.elim _ _
    rw [ze, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro x
    exact (h.2.2.1 x).1 (Subsingleton.elim _ _)

instance delta_isIso (E : Spectrum.{u}) (q : ℤ) : IsIso (delta E q) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (delta_bijective E q)

def sIso (E : Spectrum.{u}) (q : ℤ) :
    E.stableHomotopyGroup (q - 1) ≅ (suspension E).stableHomotopyGroup q :=
  (asIso (delta E q)).symm ≪≫ asIso (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)

theorem sIso_inv (E : Spectrum.{u}) (q : ℤ) :
    (sIso E q).inv =
      inv (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q) ≫
        StablePushoutMayerVietoris.deltaP (doubleCone_isPushout E).flip q := rfl


variable {E F : Spectrum.{u}}

theorem delta_natural (f : E ⟶ F) (q : ℤ) :
    Spectrum.stableHomotopyGroupMap (doubleConeMap f) q ≫ delta F q =
      delta E q ≫ Spectrum.stableHomotopyGroupMap f (q - 1) := by
  ext x
  exact ((StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (doubleCone_isPushout E).flip q).2.2.2.2
    (doubleCone_isPushout F).flip f (coneMap f) (coneMap f) (doubleConeMap f)
    (inclusion_natural f).symm (inclusion_natural f).symm (right_map f) (left_map f)).2.2 x

theorem sIso_inv_natural (f : E ⟶ F) (q : ℤ) :
    Spectrum.stableHomotopyGroupMap (suspensionMap f) q ≫ (sIso F q).inv =
      (sIso E q).inv ≫ Spectrum.stableHomotopyGroupMap f (q - 1) := by
  apply (cancel_epi (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)).mp
  simp only [sIso_inv, ← Category.assoc]
  have hc := congrArg (fun h ↦ Spectrum.stableHomotopyGroupMap h q) (collapse_natural f)
  rw [Spectrum.stableHomotopyGroupMap_comp, Spectrum.stableHomotopyGroupMap_comp] at hc
  rw [← hc]
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc, delta] using delta_natural f q

theorem sIso_natural (f : E ⟶ F) (q : ℤ) :
    Spectrum.stableHomotopyGroupMap f (q - 1) ≫ (sIso F q).hom =
      (sIso E q).hom ≫ Spectrum.stableHomotopyGroupMap (suspensionMap f) q := by
  apply (cancel_mono (sIso F q).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [sIso_inv_natural, Iso.hom_inv_id_assoc]

end StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive
