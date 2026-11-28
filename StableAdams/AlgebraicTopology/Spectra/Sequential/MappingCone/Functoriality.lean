module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SequentialMappingCone.DerivedCofiber

open Spectrum SequentialCone

noncomputable section

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

def coneMap {f g : Arrow Spectrum.{u}} (h : f ⟶ g) :
    mappingCone f.hom ⟶ mappingCone g.hom :=
  pushout.desc (h.right ≫ pushout.inl _ _)
    (coneFunctor.map h.left ≫ pushout.inr _ _) (by
      erw [← Category.assoc, ← h.w, Category.assoc, pushout.condition,
        ← Category.assoc, inclusion_natural, Category.assoc])

@[reassoc (attr := simp)] theorem coneMap_inl {f g : Arrow Spectrum.{u}} (h : f ⟶ g) :
    pushout.inl f.hom (inclusion f.left) ≫ coneMap h =
      h.right ≫ pushout.inl g.hom (inclusion g.left) := pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem coneMap_inr {f g : Arrow Spectrum.{u}} (h : f ⟶ g) :
    pushout.inr f.hom (inclusion f.left) ≫ coneMap h =
      coneFunctor.map h.left ≫ pushout.inr g.hom (inclusion g.left) :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)] theorem inl_coneCollapse (f : Arrow Spectrum.{u}) :
    pushout.inl f.hom (inclusion f.left) ≫ mappingConeCollapse f.hom =
      toZero f.right ≫ fromZero (suspension f.left) := pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem inr_coneCollapse (f : Arrow Spectrum.{u}) :
    pushout.inr f.hom (inclusion f.left) ≫ mappingConeCollapse f.hom = quotient f.left :=
  pushout.inr_desc _ _ _

theorem coneCollapse_natural {f g : Arrow Spectrum.{u}} (h : f ⟶ g) :
    coneMap h ≫ mappingConeCollapse g.hom =
      mappingConeCollapse f.hom ≫ suspensionFunctor.map h.left := by
  apply pushout.hom_ext
  · erw [coneMap_inl_assoc, inl_coneCollapse, inl_coneCollapse_assoc]
    erw [← Category.assoc h.right, toZero_ext (h.right ≫ toZero g.right),
      fromZero_ext (fromZero (suspension f.left) ≫ suspensionFunctor.map h.left)]
    rfl
  · erw [coneMap_inr_assoc, inr_coneCollapse, inr_coneCollapse_assoc]
    exact quotient_natural h.left

end

end StableAdams.SequentialMappingCone.DerivedCofiber
