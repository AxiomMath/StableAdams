module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial Opposite SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private simplexAt from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
variable {n : ℕ} (F : (ULift.{0} (Fin (n+1)))ᵒᵖ ⥤ SimplexCategory) (colour : ULift.{0} (Fin (n+1)) →o Fin 2)
variable {A B : PtSSet.{0}}

abbrev mayCotensorSourceSpectrumArrow (a c : Binerve.T.{0} n) (hac : a.as ≤ c.as)
    (f : smash (plus.obj (simplexAt F a.as)) A ⟶ B) :=
  (Lfree 0).map (cotensorPostAction f ≫ cotensorRestriction (SSet.stdSimplex.map (F.map (homOfLE hac).op)) B)

end StableAdams.EvenPicardSpectrum.MayRectification
