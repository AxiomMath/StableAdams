module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- Restriction along a monotone ordinal map preserves the labelled crossing,
including when consecutive vertices have the same image. -/
theorem mayCotensorLabelCrossing_thickening {P Q : Type} [LinearOrder P] [Fintype P]
    [LinearOrder Q] [Fintype Q] (F : Pᵒᵖ ⥤ SimplexCategory) (colour : P →o Fin 2)
    (α : Q →o P) {a b : Q} (hab : a ≤ b) (hb : colour (α b) ≠ 0)
    {A C : PtSSet.{0}}
    (f : smash (plus.obj (SSet.stdSimplex.obj (F.obj (op (α a))))) A ⟶ C) :
    (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
      mayCotensorLabelCrossing F colour (α a) (α b) f =
        mayCotensorLabelCrossing (α.monotone.functor.op ⋙ F) (colour.comp α) a b f := by
  unfold mayCotensorLabelCrossing
  rw [← Category.assoc, mayCotensorPathParameter_thickening F colour α hab hb]

open private simplexParameterMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation StableAdams.ConnectiveComplexKTheory.ContData

end StableAdams.EvenPicardSpectrum.MayRectification
