module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.InjectiveFibration
public import StableAdams.CategoryTheory.Monoidal.Mod.InternalHom
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.FreeModuleLevelMono
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty

namespace StableAdams.DayProductLevelMono

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

theorem injFib_ihomMap_free (a : ℕ) (K : PointedSSet.{0})
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : injFib p) :
    injFib ((ihom ((freeSpectrum a).obj K)).map p) := fun _ _ i hi =>
  ((ihom.adjunction ((freeSpectrum a).obj K)).hasLiftingProperty_iff i p).1
    (hp _ (whiskerLeft_free_levelTrivMono i hi a K))

end StableAdams.DayProductLevelMono
