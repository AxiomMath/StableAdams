module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ToEvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.RankAugmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ToEvenPicard
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.PointedSequence
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private D mark stage ambient rankOne evenChart fromUnary compare from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ToEvenPicard
open private bar enterMay from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev rectified := sphereMayOperatorBarGamma p
private abbrev label := mayZeroSectionGammaRankMonoidBarIso (X p) 1
private abbrev sub := selfEqRankBarSubdivisionInclude p 1 ≫ nativeMaySubdivisionGradeInclude p 1

/-- The actual weak comparison from the subdivided sphere bar to the one-object sphere bar. -/
def placRankOneSphereBarSubdivisionToLiteral : D p ⟶ bar p :=
  sub p ≫ originalMayGradeAugmentation p 1 ≫ (label p).inv

theorem placRankOneSphereBarSubdivisionToLiteral_weak :
    SSetW.IsWeakEquivalence (placRankOneSphereBarSubdivisionToLiteral p) :=
  ((selfEqRankBarSubdivisionInclude_weak p 1).comp (nativeMaySubdivisionGradeInclude_weak p 1)).comp
    ((originalMayGradeAugmentation_weak p 1).comp (SSetW.isWeakEquivalence_of_isIso (label p).inv))

private abbrev rectifiedEntry := sub p ≫ originalMayUnaryFiberInclusion p 1
private abbrev rectifiedExit := PtSSet.toSSet.map
  ((rectified p).nablaZeroIso.inv ≫ (rectifiedMayToEvenPicard p).f 0)

private theorem sub_enter :
    placRankOneSphereBarSubdivisionToLiteral p ≫ enterMay p =
      rectifiedEntry p ≫ originalMayUnaryAugmentation p := by
  simp only [placRankOneSphereBarSubdivisionToLiteral, enterMay, label, Category.assoc,
    Iso.inv_hom_id_assoc, originalMayGradeAugmentation_inclusion, rectifiedEntry]

private theorem sub_exit :
    placRankOneSphereBarToEvenPicardSimplicial p = rectifiedEntry p ≫ rectifiedExit p := by
  have h : stage p ≫ ambient p = sub p ≫ originalMayAmbientDegreeFiberMap p 1 := by
    change (selfEqRankBarSubdivisionInclude p 1 ≫ originalMaySubdivisionCoreStage p 1) ≫ _ = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (selfEqRankBarSubdivisionInclude p 1 ≫ ·)
        (originalMaySubdivisionCoreStage_toAmbient p 1)).trans (Category.assoc _ _ _).symm)
  have hzero : originalMayStrictEvenUnary p ≫ fromUnary p ≫ compare p = rectifiedExit p := by
    let a := originalMayStrictEvenLeg p
    let b := strictEvenRankComparison p
    have hz := congrArg PtSSet.toSSet.map (StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification.nablaZeroIso_inv_naturality a)
    simp only [Functor.map_comp] at hz
    change (PtSSet.toSSet.map (a.hom.app (FinPt.of 1)) ≫ fromUnary p) ≫ compare p = _
    rw [← hz, Category.assoc, ← Functor.map_comp]
    change PtSSet.toSSet.map (rectified p).nablaZeroIso.inv ≫
      PtSSet.toSSet.map ((GammaSpace.nablaMap a ≫ b).f 0) = _
    rw [originalMayStrictEvenLeg_comparison, ← Functor.map_comp]
  calc
    _ = (stage p ≫ ambient p) ≫ evenChart p ≫ strictEvenRankUnaryFiberInclusion p (rankOne) ≫
          fromUnary p ≫ compare p := (Category.assoc _ _ _).symm
    _ = rectifiedEntry p ≫ rectifiedExit p := by
      have hChart : (strictEvenRankUnaryFiber_ambientIso p (ULift.up (Int.ofNat 1))).hom ≫
          evenChart p ≫ strictEvenRankUnaryFiberInclusion p rankOne ≫ fromUnary p ≫ compare p =
            strictEvenRankUnaryFiberInclusion p rankOne ≫ fromUnary p ≫ compare p :=
        (strictEvenRankUnaryFiber_ambientIso p rankOne).hom_inv_id_assoc _
      rw [h, originalMayAmbientDegreeFiberMap]
      simp only [Category.assoc, hChart, rectifiedEntry]
      have hc : originalMayStrictEvenUnaryFiberMap p 1 ≫ strictEvenRankUnaryFiberInclusion p rankOne ≫
          fromUnary p ≫ compare p = originalMayUnaryFiberInclusion p 1 ≫ rectifiedExit p :=
        (originalMayStrictEvenUnaryFiberMap_inclusion_assoc p 1 _).trans
          (congrArg (originalMayUnaryFiberInclusion p 1 ≫ ·) hzero)
      exact congrArg (fun f => selfEqRankBarSubdivisionInclude p 1 ≫
        nativeMaySubdivisionGradeInclude p 1 ≫ f) hc

private theorem augmentation_lift :
    spaceHo.map (originalMayUnaryAugmentation p) ≫ placLiteralMayToEvenZero p =
      spaceHo.map (rectifiedExit p) := by
  let θ := Localization.isoOfHom spaceHo SSetW.weakEquivalences (originalMayUnaryAugmentation p)
    (originalMayUnaryAugmentation_weak p)
  change θ.hom ≫ θ.inv ≫ spaceHo.map (rectifiedExit p) = _
  exact θ.hom_inv_id_assoc _

theorem placRankOneSphereBarMayToEvenPicard_subdivision_map :
    spaceHo.map (placRankOneSphereBarSubdivisionToLiteral p ≫ placRankOneSphereBarMayToEvenPicard p) =
      spaceHo.map (placRankOneSphereBarToEvenPicardSimplicial p) := by
  rw [Functor.map_comp, placRankOneSphereBarMayToEvenPicard_map, ← Category.assoc, ← Functor.map_comp,
    sub_enter, Functor.map_comp, Category.assoc, augmentation_lift, ← Functor.map_comp, sub_exit]

/-- The two actual lower maps agree after the weak subdivision comparison, by a realized homotopy. -/
def placRankOneSphereBarMayToEvenPicard_subdivisionHomotopy :
    ((SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom.comp
      (SSet.toTop.map (placRankOneSphereBarSubdivisionToLiteral p)).hom).Homotopy
      (placRankOneSphereBarToEvenPicard p) := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  have h : Nonempty (SSet.Homotopy
      (placRankOneSphereBarSubdivisionToLiteral p ≫ placRankOneSphereBarMayToEvenPicard p)
      (placRankOneSphereBarToEvenPicardSimplicial p)) := by
    apply StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq
    exact placRankOneSphereBarMayToEvenPicard_subdivision_map p
  have H := (realized_homotopy h.some).some
  rw [SSet.toTop.map_comp] at H
  exact H

/-- The designated vertex in the literal bar is the image of the subdivided sphere mark. -/
def placRankOneLiteralSphereBarMark : SSet.toTop.obj (bar p) :=
  (SSet.toTop.map (placRankOneSphereBarSubdivisionToLiteral p)).hom (mark p)

private theorem map_piOne_of_weak {A B : SSet.{1}} (f : A ⟶ B) (h : SSetW.IsWeakEquivalence f)
    (x : SSet.toTop.obj A) : Function.Bijective (FundamentalGroup.map (SSet.toTop.map f).hom x) := by
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup (x := x)
  let d := HomotopyGroup.pi1MulEquivFundamentalGroup (x := (SSet.toTop.map f).hom x)
  have hn (a : HomotopyGroup (Fin 1) _ x) :
      FundamentalGroup.map (SSet.toTop.map f).hom x (e a) =
        d (homotopyGroupMap (Fin 1) (SSet.toTop.map f).hom x a) := by
    induction a using Quotient.inductionOn with
    | h a => rfl
  have heq : FundamentalGroup.map (SSet.toTop.map f).hom x =
      d ∘ homotopyGroupMap (Fin 1) (SSet.toTop.map f).hom x ∘ e.symm := by
    funext a
    exact (congrArg (FundamentalGroup.map (SSet.toTop.map f).hom x) (e.apply_symm_apply a).symm).trans
      (hn (e.symm a))
  rw [heq]
  exact d.bijective.comp ((h.2 0 x).comp e.symm.bijective)

/-- The actual bottom arrow in the corrected unary square is an isomorphism on the ordinary group. -/
theorem placRankOneSphereBarMayToEvenPicard_onPiOne_bijective :
    Function.Bijective (FundamentalGroup.map (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
      (placRankOneLiteralSphereBarMark p)) := by
  let A := (SSet.toTop.map (placRankOneSphereBarSubdivisionToLiteral p)).hom
  let B := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
  let x := mark p
  let H := placRankOneSphereBarMayToEvenPicard_subdivisionHomotopy p
  let t := FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)
  have eq : FundamentalGroup.map (B.comp A) x =
      t.symm ∘ FundamentalGroup.map (placRankOneSphereBarToEvenPicard p) x := by
    funext l
    exact (t.symm_apply_apply _).symm.trans
      (congrArg t.symm (H.fundamentalGroupMulEquivOfPath_evalAt_map x l))
  have h : Function.Bijective (FundamentalGroup.map (B.comp A) x) := by
    rw [eq]
    exact t.symm.bijective.comp (placRankOneSphereBarToEvenPicard_onPiOne_bijective p)
  rw [FundamentalGroup.map_comp] at h
  exact (Function.Bijective.of_comp_iff _ (map_piOne_of_weak _ (placRankOneSphereBarSubdivisionToLiteral_weak p) x)).mp h

private theorem literal_connected : PathConnectedSpace (SSet.toTop.obj (bar p)) :=
  selfEqRankMonoidPointedSeq_connected (X p) 1

/-- The actual bottom arrow detects the ordinary fundamental group at every sphere-bar point. -/
theorem placRankOneSphereBarMayToEvenPicard_onPiOne_bijective_at (y : SSet.toTop.obj (bar p)) :
    Function.Bijective (FundamentalGroup.map (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom y) := by
  let _ := literal_connected p
  let F := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
  let x := placRankOneLiteralSphereBarMark p
  let c : Path x y := PathConnectedSpace.somePath _ _
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath c
  let d := FundamentalGroup.fundamentalGroupMulEquivOfPath (c.map F.continuous)
  have h : FundamentalGroup.map F y = d ∘ FundamentalGroup.map F x ∘ e.symm := by
    funext a
    exact (congrArg (FundamentalGroup.map F y) (e.apply_symm_apply a).symm).trans
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath F c (e.symm a))
  change Function.Bijective (FundamentalGroup.map F y)
  rw [h]
  exact d.bijective.comp ((placRankOneSphereBarMayToEvenPicard_onPiOne_bijective p).comp e.symm.bijective)

end StableAdams.PLocalStableAdamsConjecture
