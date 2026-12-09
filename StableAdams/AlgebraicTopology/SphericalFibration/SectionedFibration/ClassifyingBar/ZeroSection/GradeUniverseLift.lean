module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpaceUniverseLift
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import all StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneUpstreamIntegralRank
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

open private castGamma from StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace

noncomputable section

set_option autoImplicit false

namespace StableAdams.SectionedFibrationClassification.CBar

private def natGradePointIso (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    MonoidGamma.ptVec (ULift.{1} ℕ) Y ≅ ptUL.obj (MonoidGamma.ptVec ℕ Y) where
  hom := ⟨fun a ↦ ULift.up (downV a), rfl⟩
  inv := ⟨fun a ↦ upV a.down, rfl⟩
  hom_inv_id := Pointed.Hom.ext (funext upV_downV)
  inv_hom_id := Pointed.Hom.ext (funext fun _ ↦ rfl)

private def natGradeLevelIso (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    natU.{1}.obj.obj Y ≅ (gammaUL natGammaSpace).obj.obj Y :=
  NatIso.ofComponents (fun _ ↦ natGradePointIso Y) (fun _ ↦ rfl)

private def natGradeDiagramIso : natU.{1}.obj ≅ (gammaUL natGammaSpace).obj :=
  NatIso.ofComponents natGradeLevelIso fun {_ _} d ↦ by
    refine NatTrans.ext (funext fun _ ↦ Pointed.Hom.ext (funext fun a ↦ ?_))
    exact congrArg ULift.up (downV_push d a)

/-- Identify levelwise lifted vectors with the universe lift of the legacy natural-grade space. -/
def natGradeLiftIso : natU.{1} ≅ gammaUL natGammaSpace :=
  ObjectProperty.isoMk IsReduced natGradeDiagramIso

/-- The specified legacy integer rank map, lifted in its pointed Γ-model. -/
def liftedLegacyNatToInt : gammaUL natGammaSpace ⟶ liftedIntegerGamma :=
  ObjectProperty.homMk (CategoryTheory.Functor.whiskerRight
    StableAdams.ConnectiveComplexKTheory.KGeom.natToInt.hom ptSSetUL)

theorem natGradeLiftIso_cast :
    natGradeLiftIso.hom ≫ liftedLegacyNatToInt = castGamma ≫ coefficientIso.hom := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Pointed.Hom.ext (funext fun _ ↦ rfl)))

end StableAdams.SectionedFibrationClassification.CBar
