module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
noncomputable section
universe u

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

abbrev spectrumDegreeEvaluation (k : ℕ) (n : SimplexCategoryᵒᵖ) : Spectrum.{u} ⥤ Pointed.{u} :=
  Spectrum.level k ⋙ (evaluation _ _).obj n

variable {E F : Spectrum.{u}} (a b : E ⟶ F) (k : ℕ) (n : SimplexCategoryᵒᵖ)

private abbrev degreeColimit :=
  isColimitOfHasCoequalizerOfPreservesColimit (spectrumDegreeEvaluation k n) a b

def spectrumDegreeCoequalizerIso (h : PairImagesDisjoint ((a.f k).app n) ((b.f k).app n)) :
    ((coequalizer a b).E k).obj n ≅ degreeCoequalizerPoint ((a.f k).app n) ((b.f k).app n) :=
  (degreeColimit a b k n).coconePointUniqueUpToIso (degreeCoequalizerIsColimit _ _ h)

theorem spectrumDegreeCoequalizerIso_projection (h : PairImagesDisjoint ((a.f k).app n) ((b.f k).app n)) :
    (((coequalizer.π a b).f k).app n) ≫ (spectrumDegreeCoequalizerIso a b k n h).hom =
      degreeCoequalizerProjection _ _ h :=
  (degreeColimit a b k n).comp_coconePointUniqueUpToIso_hom (degreeCoequalizerIsColimit _ _ h)
    WalkingParallelPair.one

open WalkingParallelPairHom

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
