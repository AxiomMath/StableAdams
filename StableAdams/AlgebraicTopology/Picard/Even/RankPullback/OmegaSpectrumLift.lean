module

public import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section
namespace StableAdams.EvenPicardSpectrum

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable (p : ℕ) [Fact p.Prime]

abbrev rankSquareMap (E : GammaSpace.{1}) (r : E ⟶ rankGammaTarget) :
    spQ (qFunctor.obj (nablaFunctor.obj E)) ⟶ spQ rankSpectrumTarget :=
  spQMap (qFunctor.map (nablaFunctor.map r))

abbrev picardSquareMap (E : GammaSpace.{1}) (j : E ⟶ picardGamma p) :
    spQ (qFunctor.obj (nablaFunctor.obj E)) ⟶
      spQ (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum (presentation p) (monoidalPresentation p)) :=
  spQMap (qFunctor.map (nablaFunctor.map j))

theorem evenRankSquare_spectrum {E : GammaSpace.{1}} (j : E ⟶ picardGamma p)
    (r : E ⟶ rankGammaTarget) (hr : j ≫ rankGamma p = r ≫ doubleGamma) :
    picardSquareMap p E j ≫ spQMap (rankSpectrum p) =
      rankSquareMap E r ≫ spQMap doubleSpectrum := by
  change qFunctor.map (nablaFunctor.map j) ≫ qFunctor.map (nablaFunctor.map (rankGamma p)) =
    qFunctor.map (nablaFunctor.map r) ≫ qFunctor.map (nablaFunctor.map doubleGamma)
  simpa only [Functor.map_comp] using congrArg (fun f => qFunctor.map (nablaFunctor.map f)) hr

def evenPicardLift {E : GammaSpace.{1}} (j : E ⟶ picardGamma p) (r : E ⟶ rankGammaTarget)
    (hr : j ≫ rankGamma p = r ≫ doubleGamma) :
    spQ (qFunctor.obj (nablaFunctor.obj E)) ⟶ evenPicard p :=
  comparison Positive.stF (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)
    (picardSquareMap p E j) (rankSquareMap E r) (evenRankSquare_spectrum p j r hr)

@[reassoc]
theorem evenPicardLift_projection {E : GammaSpace.{1}} (j : E ⟶ picardGamma p)
    (r : E ⟶ rankGammaTarget) (hr : j ≫ rankGamma p = r ≫ doubleGamma) :
    evenPicardLift p j r hr ≫ evenProjection p = picardSquareMap p E j :=
  comparison_fst _ _ _ _ _ _

end StableAdams.EvenPicardSpectrum
