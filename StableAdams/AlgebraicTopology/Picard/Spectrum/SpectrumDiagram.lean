module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory SSet

 StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PicardGammaSpace.PicardSpectralDiagram

noncomputable section
universe u
attribute [-instance] CategoryTheory.catToReflQuiver

variable (A : GammaSpace.{u})

abbrev raw : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Spectrum.{u} := ParametrizedSpectrification.shiftFunctor A ⋙ nablaFunctor
abbrev diagram : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Spectrum.{u} := raw A ⋙ Spectrum.qFunctor

end
end StableAdams.PicardGammaSpace.PicardSpectralDiagram
