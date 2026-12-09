module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
public import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SuspensionBoundaryPushout

theorem endpoints_positive (E : Spectrum.{u}) :
    endpoints E ≫ positiveInterval E =
      Spectrum.toZero (E ⨿ E) ≫ Spectrum.fromZero (suspension E) := by
  apply coprod.hom_ext
  · simp only [endpoints, coprod.inl_desc, positiveInterval_zero,
      ← Category.assoc, Spectrum.toZero_ext]
  · simp only [endpoints, coprod.inr_desc, positiveInterval_one,
      ← Category.assoc, Spectrum.toZero_ext]

def suspensionBoundaryCocone (E : Spectrum.{u}) :
    PushoutCocone (endpoints E) (Spectrum.toZero (E ⨿ E)) :=
  PushoutCocone.mk (positiveInterval E) (Spectrum.fromZero _) (endpoints_positive E)

def suspensionBoundaryIsColimit (E : Spectrum.{u}) :
    IsColimit (suspensionBoundaryCocone E) := by
  apply PushoutCocone.isColimitAux'
  intro s
  have h0 : tensorEndpoint E 0 ≫ s.inl =
      Spectrum.toZero E ≫ Spectrum.fromZero s.pt := by
    have h := congrArg (fun f ↦ coprod.inl ≫ f) s.condition
    simpa only [endpoints, coprod.inl_desc, ← Category.assoc,
      Spectrum.toZero_ext, Spectrum.fromZero_ext] using h
  have h1 : tensorEndpoint E 1 ≫ s.inl =
      Spectrum.toZero E ≫ Spectrum.fromZero s.pt := by
    have h := congrArg (fun f ↦ coprod.inr ≫ f) s.condition
    simpa only [endpoints, coprod.inr_desc, ← Category.assoc,
      Spectrum.toZero_ext, Spectrum.fromZero_ext] using h
  let c := coneDesc s.inl h1
  have hc : inclusion E ≫ c = Spectrum.toZero E ≫ Spectrum.fromZero s.pt := by
    rw [← tensorEndpoint_zero_quot, Category.assoc, tensorQuot_coneDesc]
    exact h0
  refine ⟨suspensionDesc c hc, ?_, ?_, ?_⟩
  · change positiveInterval E ≫ suspensionDesc c hc = s.inl
    simp only [positiveInterval, Category.assoc, quotient_suspensionDesc, c,
      tensorQuot_coneDesc]
  · exact (Spectrum.fromZero_ext _).trans (Spectrum.fromZero_ext _).symm
  · intro f hf _
    change positiveInterval E ≫ f = s.inl at hf
    apply quotient_hom_ext
    apply tensorQuot_hom_ext
    change positiveInterval E ≫ f = positiveInterval E ≫ suspensionDesc c hc
    rw [hf]
    simp only [positiveInterval, Category.assoc, quotient_suspensionDesc, c,
      tensorQuot_coneDesc]

theorem suspensionBoundary_isPushout (E : Spectrum.{u}) :
    IsPushout (endpoints E) (Spectrum.toZero (E ⨿ E))
      (positiveInterval E) (Spectrum.fromZero (suspension E)) :=
  IsPushout.of_isColimit (suspensionBoundaryIsColimit E)

end StableAdams.SuspensionBoundaryPushout
