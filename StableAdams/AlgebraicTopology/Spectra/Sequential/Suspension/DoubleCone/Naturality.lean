module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Collapse
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone

set_option backward.isDefEq.respectTransparency false

variable {E F G : Spectrum.{u}}

abbrev coneMap (f : E ⟶ F) : cone E ⟶ cone F := coneFunctor.map f

abbrev suspensionMap (f : E ⟶ F) : suspension E ⟶ suspension F := suspensionFunctor.map f

def doubleConeMap (f : E ⟶ F) : doubleCone E ⟶ doubleCone F :=
  pushout.desc (coneMap f ≫ left F) (coneMap f ≫ right F) (by
    calc
      _ = f ≫ inclusion F ≫ left F := by rw [← Category.assoc, ← inclusion_natural, Category.assoc]
      _ = f ≫ inclusion F ≫ right F := congrArg (fun h ↦ f ≫ h) (show inclusion F ≫ left F = inclusion F ≫ right F from pushout.condition)
      _ = _ := by rw [← Category.assoc, inclusion_natural, Category.assoc])

@[reassoc (attr := simp)] theorem left_map (f : E ⟶ F) :
    left E ≫ doubleConeMap f = coneMap f ≫ left F :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem right_map (f : E ⟶ F) :
    right E ≫ doubleConeMap f = coneMap f ≫ right F :=
  pushout.inr_desc _ _ _

theorem collapse_natural (f : E ⟶ F) :
    doubleConeMap f ≫ doubleConeCollapse F =
      doubleConeCollapse E ≫ suspensionMap f := by
  apply pushout.hom_ext
  · change (left E ≫ doubleConeMap f) ≫ doubleConeCollapse F =
      (left E ≫ doubleConeCollapse E) ≫ suspensionMap f
    rw [left_map, left_collapse, Category.assoc, left_collapse]
    rw [← Category.assoc,
      Spectrum.toZero_ext (coneMap f ≫ Spectrum.toZero (cone F)),
      Category.assoc, Spectrum.fromZero_ext (Spectrum.fromZero (suspension E) ≫ suspensionMap f)]
  · change (right E ≫ doubleConeMap f) ≫ doubleConeCollapse F =
      (right E ≫ doubleConeCollapse E) ≫ suspensionMap f
    rw [right_map, right_collapse, Category.assoc, right_collapse]
    exact quotient_natural f

theorem delta_natural (f : E ⟶ F) (q : ℤ) :
    Spectrum.stableHomotopyGroupMap (doubleConeMap f) q ≫ delta F q =
      delta E q ≫ Spectrum.stableHomotopyGroupMap f (q - 1) := by
  ext x
  exact ((StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (doubleCone_isPushout E) q).2.2.2.2
    (doubleCone_isPushout F) f (coneMap f) (coneMap f) (doubleConeMap f)
    (inclusion_natural f).symm (inclusion_natural f).symm (left_map f) (right_map f)).2.2 x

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

end StableAdams.SequentialMappingCone.OrderedStableSuspension
