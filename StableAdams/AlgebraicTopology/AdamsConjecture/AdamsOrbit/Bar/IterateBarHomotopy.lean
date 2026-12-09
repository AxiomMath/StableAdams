module

public import Mathlib.CategoryTheory.Category.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {E F : Spectrum.{1}} (a : E ⟶ E) (b : F ⟶ F) (f : E ⟶ F)
  (hf : IsStableWeakEquivalence f) (H : Spectrum.tensor E interval ⟶ F)
  (h₀ : tensorEndpoint E 0 ≫ H = a ≫ f) (h₁ : tensorEndpoint E 1 ≫ H = f ≫ b)

private abbrev constantHomotopy := StableAdams.HomotopyCoequalizerCylinder.intervalProjection E ≫ f

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
