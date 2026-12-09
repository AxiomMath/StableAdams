module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.OmegaSpectrumLift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.EvenPicardSpectrum

open Limits StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
open StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

def picardBaseLift (p : ℕ) [Fact p.Prime] {E : GammaSpace.{1}}
    (j : E ⟶ picardGamma p) (r : E ⟶ rankGammaTarget)
    (h : j ≫ rankGamma p = r ≫ doubleGamma) :
    E.nabla ⟶ (evenPicard p : Spectrum.{1}) :=
  qUnitNat.app E.nabla ≫ (evenPicardLift p j r h : _ ⟶ _)

@[reassoc]
theorem picardBaseLift_projection (p : ℕ) [Fact p.Prime] {E : GammaSpace.{1}}
    (j : E ⟶ picardGamma p) (r : E ⟶ rankGammaTarget)
    (h : j ≫ rankGamma p = r ≫ doubleGamma) :
    picardBaseLift p j r h ≫ (evenProjection p : (evenPicard p : Spectrum.{1}) ⟶ _) =
      GammaSpace.nablaMap j ≫ qUnitNat.app (picardGamma p).nabla := by
  have hp : (evenPicardLift p j r h : _ ⟶ (evenPicard p : Spectrum.{1})) ≫
      (evenProjection p : (evenPicard p : Spectrum.{1}) ⟶ _) = qFunctor.map (nablaFunctor.map j) :=
    evenPicardLift_projection p j r h
  exact (Category.assoc (qUnitNat.app E.nabla) _ _).trans
    ((congrArg (fun f => qUnitNat.app E.nabla ≫ f) hp).trans
      (qUnitNat.naturality (nablaFunctor.map j)).symm)

end StableAdams.EvenPicardSpectrum
