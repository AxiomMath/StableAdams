module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
import StableAdams.Topology.Category.CGWH.OrbitQuotient
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CGWH
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

private abbrev d₀ := Opposite.op (SimplexCategory.mk 0)
private abbrev d₁ := Opposite.op (SimplexCategory.mk 1)
private abbrev S := zeroRS 1
private abbrev B (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1) :=
  rigidBar (RF.obj A) X J S
private abbrev E (A : RigSObj.{u}) (J : Vec 1) :=
  SSet.toTop.obj (((RF.obj A).X.sec 1 J).obj S)
private abbrev c (X : SmashPow.PtSSet.{u}) (J : Vec 1) :
    RigidObCoord (selfEqFixedSmash X) (mayGrade J) S :=
  (ptVS (selfEqFixedSmash X) (mayGrade J) S, 1)

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1)
  (p : PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop))

private theorem eval_zero (v : ObCoordT (selfEqFixedSmash X) (mayGrade J)) :
    evalFun (RF.obj A) X J S v p =
      bP (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop) p := by
  change (nat (PtoNE _ _ p)).val (zero 1) _ = (nat (PtoNE _ _ p)).val (zero 1) _
  congr 1
  funext s
  exact False.elim (Fin.succ_ne_zero s.val (Finset.mem_singleton.mp s.property))

theorem rankOneF3_evaluate_correctedFrameSimplex (g : GK (rankOneFactors X J)) :
    TopCat.toSSetObjEquiv (E A J) d₁
      (((rigidEvalNat (RF.obj A) X J).app S).app d₁
        (correctedFrameSimplex A X J g p)) =
    ContinuousMap.const _
      (bP (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop) p) := by
  apply ContinuousMap.ext
  intro t
  let e : (B A X J).Mor := (c X J, frameLabel X J g, p)
  let F := (insBar (RF.obj A) X J S).functor
  calc
    _ = evalFun (RF.obj A) X J S (F.obMap ((B A X J).src e)).1
        (F.obMap ((B A X J).src e)).2 := rfl
    _ = evalFun (RF.obj A) X J S (F.obMap ((B A X J).tgt e)).1
        (F.obMap ((B A X J).tgt e)).2 := by
      let G := F.comp (evalFunctor (RF.obj A) X J S)
      exact (G.src_morMap e).symm.trans (G.tgt_morMap e)
    _ = _ := by
      rw [(corrected_zero_bar_edge A X J g p).2]
      exact eval_zero A X J p _

private abbrev Frames (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1) :=
  PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop)

private def frameObjects (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1) :
    KArrowFunctor (discCat (Frames A X J) inferInstance) (B A X J) where
  obMap r := (c X J, r)
  morMap r := (B A X J).ident (c X J, r)
  continuous_obMap := by
    change Continuous fun r : Frames A X J =>
      (show KSpace (RigidObCoord (selfEqFixedSmash X) (mayGrade J) S × Frames A X J)
        from (c X J, r))
    exact StableAdams.SectionedFibrationClassification.CBar.CorrData.continuous_toKSpace_pair continuous_const continuous_id
  continuous_morMap := by
    apply (B A X J).continuous_ident.comp
    change Continuous fun r : Frames A X J =>
      (show KSpace (RigidObCoord (selfEqFixedSmash X) (mayGrade J) S × Frames A X J)
        from (c X J, r))
    exact StableAdams.SectionedFibrationClassification.CBar.CorrData.continuous_toKSpace_pair continuous_const continuous_id
  src_morMap r := (B A X J).src_ident (c X J, r)
  tgt_morMap r := (B A X J).tgt_ident (c X J, r)
  morMap_ident _ := rfl
  morMap_comp r s h := by
    change r = s at h
    subst s
    let e := (B A X J).ident (c X J, r)
    change e = (B A X J).comp e e _
    simpa only [(B A X J).src_ident (c X J, r), e] using ((B A X J).ident_comp e).symm

def rankOneF3_moving_frame :
    TopCat.toSSet.obj (TopCat.of (Frames A X J)) ⟶ (B A X J).singNerve :=
  (discCat.singIso inferInstance).inv ≫ (frameObjects A X J).singNerveMap

theorem rankOneF3_evaluate_moving_frame :
    rankOneF3_moving_frame A X J ≫ (rigidEvalNat (RF.obj A) X J).app S =
      TopCat.toSSet.map (TopCat.ofHom
        (bP (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop))) := by
  ext Δ z
  apply (TopCat.toSSetObjEquiv (E A J) Δ).injective
  apply ContinuousMap.ext
  intro t
  let r := TopCat.toSSetObjEquiv (TopCat.of (Frames A X J)) Δ z t
  let F := (insBar (RF.obj A) X J S).functor
  change evalFun (RF.obj A) X J S (F.obMap (c X J, r)).1 (F.obMap (c X J, r)).2 = _
  exact eval_zero A X J r _

theorem rankOneF3_evaluate_transport_restriction
    (path : C(I, Frames A X J)) (β : C(I, E A J))
    (hpath : ∀ t, bP (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop) (path t) = β t) :
    let lift : C(ULift.{u} I, I) := ⟨ULift.down, continuous_uliftDown⟩
    TopCat.toSSet.map (TopCat.ofHom (path.comp lift)) ≫ rankOneF3_moving_frame A X J ≫
      (rigidEvalNat (RF.obj A) X J).app S = TopCat.toSSet.map (TopCat.ofHom (β.comp lift)) := by
  dsimp only
  rw [rankOneF3_evaluate_moving_frame]
  let lift : C(ULift.{u} I, I) := ⟨ULift.down, continuous_uliftDown⟩
  let f : TopCat.of (ULift.{u} I) ⟶ TopCat.of (Frames A X J) := TopCat.ofHom (path.comp lift)
  let b : TopCat.of (Frames A X J) ⟶ E A J :=
    TopCat.ofHom (bP (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop))
  calc
    _ = TopCat.toSSet.map (f ≫ b) := (TopCat.toSSet.map_comp f b).symm
    _ = _ := by
      apply congrArg TopCat.toSSet.map
      apply TopCat.hom_ext
      exact ContinuousMap.ext (fun t => hpath t.down)

end StableAdams.RankOneFiberDegree
