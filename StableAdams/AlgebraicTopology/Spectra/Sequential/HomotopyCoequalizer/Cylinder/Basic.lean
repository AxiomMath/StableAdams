module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

universe u
noncomputable section

namespace StableAdams.FreeSequentialSpectra

open StableAdams.SequentialMappingCone.SequentialCone

variable {E F : Spectrum.{u}} (a b : E ⟶ F)

def endpoints (E : Spectrum.{u}) : E ⨿ E ⟶ Spectrum.tensor E interval :=
  coprod.desc (tensorEndpoint E 0) (tensorEndpoint E 1)

def parallelCylinder : Spectrum.{u} := pushout (coprod.desc a b) (endpoints E)

def base : F ⟶ parallelCylinder a b := pushout.inl _ _

def homotopy : Spectrum.tensor E interval ⟶ parallelCylinder a b := pushout.inr _ _

theorem endpoint_zero : tensorEndpoint E 0 ≫ homotopy a b = a ≫ base a b := by
  have h := congrArg (fun f ↦ coprod.inl ≫ f)
    (pushout.condition (f := coprod.desc a b) (g := endpoints E))
  simpa only [Category.assoc, coprod.inl_desc_assoc, endpoints, parallelCylinder, homotopy, base] using h.symm

theorem endpoint_one : tensorEndpoint E 1 ≫ homotopy a b = b ≫ base a b := by
  have h := congrArg (fun f ↦ coprod.inr ≫ f)
    (pushout.condition (f := coprod.desc a b) (g := endpoints E))
  simpa only [Category.assoc, coprod.inr_desc_assoc, endpoints, parallelCylinder, homotopy, base] using h.symm

def positiveInterval (E : Spectrum.{u}) :
    Spectrum.tensor E interval ⟶ suspension E :=
  tensorQuot E ≫ quotient E

theorem positiveInterval_zero (E : Spectrum.{u}) :
    tensorEndpoint E 0 ≫ positiveInterval E =
      Spectrum.toZero E ≫ Spectrum.fromZero (suspension E) := by
  rw [positiveInterval, ← Category.assoc, tensorEndpoint_zero_quot, inclusion_quotient]

theorem positiveInterval_one (E : Spectrum.{u}) :
    tensorEndpoint E 1 ≫ positiveInterval E =
      Spectrum.toZero E ≫ Spectrum.fromZero (suspension E) := by
  rw [positiveInterval, ← Category.assoc, tensorEndpoint_one_quot, Category.assoc]
  congr 1
  exact Spectrum.fromZero_ext _

theorem collapse_condition :
    coprod.desc a b ≫ (Spectrum.toZero F ≫ Spectrum.fromZero (suspension E)) =
      endpoints E ≫ positiveInterval E := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc, endpoints, coprod.inl_desc_assoc, positiveInterval_zero]
    rw [← Category.assoc, Spectrum.toZero_ext (a ≫ Spectrum.toZero F)]
  · rw [coprod.inr_desc_assoc, endpoints, coprod.inr_desc_assoc, positiveInterval_one]
    rw [← Category.assoc, Spectrum.toZero_ext (b ≫ Spectrum.toZero F)]

def collapse : parallelCylinder a b ⟶ suspension E :=
  pushout.desc (Spectrum.toZero F ≫ Spectrum.fromZero (suspension E))
    (positiveInterval E) (collapse_condition a b)

@[simp] theorem base_collapse :
    base a b ≫ collapse a b = Spectrum.toZero F ≫ Spectrum.fromZero (suspension E) :=
  pushout.inl_desc _ _ _

@[simp] theorem homotopy_collapse :
    homotopy a b ≫ collapse a b = positiveInterval E :=
  pushout.inr_desc _ _ _

theorem positiveInterval_apply (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.E n).obj k) (t : interval.obj k) :
    (((positiveInterval E).f n).app k).toFun (PointedSmash.mk x (some t)) =
      PointedSmash.mk x (CircleQuotient.quot.app k t) := rfl

theorem cylinderIsPushout :
    IsPushout (coprod.desc a b) (endpoints E) (base a b) (homotopy a b) :=
  IsPushout.of_hasPushout _ _

end StableAdams.FreeSequentialSpectra
