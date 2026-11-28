module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ZeroSpaceUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ZeroSpaceToEvenPicard
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.LoopClassNaturality

@[expose] public section

/-!
# Native even Picard units on the actual lower May comparison
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private sphereBar from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private literalOmega from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent
open private evenQUnit from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private qTrace_unit trace_changePoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (p : ℕ) [Fact p.Prime]

local notation "T" => mayZeroSectionSpectrum p

private theorem roof_qUnit_map :
    spaceHo.map (placLiteralMayOmegaToEvenSimplicial p ≫ evenQUnit p) =
      (derivedZeroSpaceFacIso.app T).inv ≫ derivedZeroSpace.map (mayToEvenPicardHo p) ≫
        (derivedZeroSpaceFacIso.app (evenPicardSpectrum p)).hom := by
  rw [Functor.map_comp, placLiteralMayOmegaToEvenSimplicial_map]
  change
    ((derivedZeroSpaceFacIso.app T).inv ≫ derivedZeroSpace.map (mayToEvenPicardHo p) ≫
      (evenPicardZeroSpaceIso p).hom) ≫ spaceHo.map (evenQUnit p) = _
  rw [Category.assoc, Category.assoc, evenPicardZeroSpaceIso_qUnit]
  rfl

/-- The actual representative of the May roof preserves the unit coordinate
at every ordinary basepoint of literal May Q. -/
theorem placLiteralMayOmegaPiOneUnits_toEven
    (x : literalOmega p) (u : FundamentalGroup _ x) :
    let f := (SSet.toTop.map (placLiteralMayOmegaToEvenSimplicial p)).hom
    placEvenPicardPointUnitEquiv p (f x) (FundamentalGroup.map f x u) =
      placLiteralMayOmegaPiOneUnits p x u := by
  dsimp only
  let f := placLiteralMayOmegaToEvenSimplicial p
  let fR := (SSet.toTop.map f).hom
  let jR := realizedSpectrumMap (evenPicardSpectrum p).qUnitHom
  have ht := placQZeroTrace_of_simplicial (E := T) (F := evenPicardSpectrum p)
    (mayToEvenPicardHo p) (f ≫ evenQUnit p) (roof_qUnit_map p) x u
  rw [SSet.toTop.map_comp f (evenQUnit p)] at ht
  change Multiplicative.toAdd (placQZeroTrace (evenPicardSpectrum p) _
    (FundamentalGroup.map (jR.comp fR) x u)) = _ at ht
  rw [FundamentalGroup.map_comp jR fR x] at ht
  change Multiplicative.toAdd (placQZeroTrace (evenPicardSpectrum p) _
    (FundamentalGroup.map jR (fR x) (FundamentalGroup.map fR x u))) = _ at ht
  rw [qTrace_unit (evenPicardSpectrum p) (fR x) (FundamentalGroup.map fR x u)] at ht
  rw [placLiteralMayOmegaPiOneUnits_apply, mayZeroSectionSpectrumQCoordEquiv_apply]
  exact congrArg (fun t => Additive.toMul (placEvenStableQCoordEquiv p t)) ht

/-- The native lower arrow and the literal sphere bar give the same unit
coordinate on each class at the actual source point. -/
theorem placRankOneSphereBarPiOneUnits_toEven
    (x : SSet.toTop.obj (sphereBar p)) (u : FundamentalGroup _ x) :
    let k := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
    placEvenPicardPointUnitEquiv p (k x) (FundamentalGroup.map k x u) =
      placRankOneSphereBarPiOneUnits p x u := by
  dsimp only
  let f := (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom
  let g := (SSet.toTop.map (placLiteralMayOmegaToEvenSimplicial p)).hom
  let k := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
  let H := placRankOneSphereBarToLiteralOmega_evenHomotopy p
  have h := trace_changePoint (evenPicardSpectrum p) (H.evalAt x)
    (FundamentalGroup.map (g.comp f) x u)
  rw [H.fundamentalGroupMulEquivOfPath_evalAt_map x u] at h
  change traceHom (evenPicardSpectrum p) (k x) (FundamentalGroup.map k x u) =
    traceHom (evenPicardSpectrum p) (g (f x)) (FundamentalGroup.map (g.comp f) x u) at h
  rw [FundamentalGroup.map_comp g f x] at h
  exact (congrArg (fun t => Additive.toMul
    (placEvenStableQCoordEquiv p (Multiplicative.toAdd t))) h).trans
    ((placLiteralMayOmegaPiOneUnits_toEven p (f x) (FundamentalGroup.map f x u)).trans
      (placRankOneSphereBarPiOneUnits_apply p x u).symm)

end StableAdams.PLocalStableAdamsConjecture
