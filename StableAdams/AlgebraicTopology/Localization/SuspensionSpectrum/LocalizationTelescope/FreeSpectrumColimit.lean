module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.SingularCocone
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

namespace StableAdams.LocalizationTelescopeStages


local instance (X : PtCat.{0}) : TopologicalSpace X.carrier := (X : PtSp.{0}).top

variable (S : Submonoid ℤ) {X Y : PtSp.{0}} (f : PtHom X Y)

variable (X : PtSp.{0})

def freeStageCocone : Cocone (stageSing S X ⋙ freeSpectrum 0) :=
  (freeSpectrum 0).mapCocone (stageSingCocone S X)

def freeStage_isColimit : IsColimit (freeStageCocone S X) := by
  have : PreservesColimitsOfSize.{0, 0} (freeSpectrum 0) :=
    (freeSpectrumAdj 0).leftAdjoint_preservesColimits
  exact isColimitOfPreserves (freeSpectrum 0) (stageSing_isColimit S X)

theorem freeStage_leg (r : ℕ) :
    (freeStageCocone S X).ι.app r =
      (freeSpectrum 0).map
        (ptMap (pointSingMap (TopCat.ofHom (lsStage S X r)) (lsStage_base S X r))) :=
  rfl

theorem freeStage_leg_zero :
    (freeStageCocone S X).ι.app 0 =
      (freeSpectrum 0).map
        (ptMap (pointSingMap (TopCat.ofHom (eta S X)) (eta_base S X))) := rfl

variable (E : CofSp)

end StableAdams.LocalizationTelescopeStages
