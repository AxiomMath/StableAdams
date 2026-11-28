module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.MovingFrameEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory CategoryTheory.Limits Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private d₀ d₁ S B c in StableAdams.RankOneFiberDegree.frame_relative_forward
open private arrowSimplex in StableAdams.RankOneFiberDegree.correctedFrameSimplex
open private frameObjects in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame

private abbrev L := TopCat.toSSet.obj (TopCat.of (ULift.{u} I))

private def endpoint (t : I) : (Δ[0] : SSet.{u}) ⟶ L :=
  SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.symm (ULift.up t))

private abbrev pathPair := pushout (endpoint 1 : Δ[0] ⟶ L) (endpoint 0)
private abbrev secondEnd : (Δ[0] : SSet.{u}) ⟶ pathPair :=
  endpoint 1 ≫ pushout.inr (endpoint 1) (endpoint 0)

/-- The two lifted path domains glued in order to the represented forward edge. -/
abbrev pathEdgeShape : SSet.{u} :=
  pushout secondEnd (SSet.stdSimplex.δ.{u} (1 : Fin 2))

private abbrev transportIn : L ⟶ pathEdgeShape :=
  pushout.inl (endpoint 1) (endpoint 0) ≫
    pushout.inl secondEnd (SSet.stdSimplex.δ.{u} (1 : Fin 2))

private abbrev correctionIn : L ⟶ pathEdgeShape :=
  pushout.inr (endpoint 1) (endpoint 0) ≫
    pushout.inl secondEnd (SSet.stdSimplex.δ.{u} (1 : Fin 2))

private abbrev edgeIn : (Δ[1] : SSet.{u}) ⟶ pathEdgeShape :=
  pushout.inr secondEnd (SSet.stdSimplex.δ.{u} (1 : Fin 2))

private abbrev markIn : (Δ[0] : SSet.{u}) ⟶ pathEdgeShape :=
  SSet.stdSimplex.δ.{u} (0 : Fin 2) ≫ edgeIn

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1)

private abbrev Frames := PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop)

private def movingLeg (f : C(ULift.{u} I, Frames A X J)) : L ⟶ (B A X J).singNerve :=
  TopCat.toSSet.map (TopCat.ofHom f) ≫ rankOneF3_moving_frame A X J

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 900000 in
private theorem moving_vertex (r : Frames A X J) :
    (rankOneF3_moving_frame A X J).app d₀ (TopCat.toSSetObj₀Equiv.symm r) =
      (B A X J).singBase (c X J, r) d₀ := by
  let disc := discCat (Frames A X J) inferInstance
  let e : disc.singNerve ≅ TopCat.toSSet.obj (TopCat.of (Frames A X J)) :=
    discCat.singIso (F := Frames A X J) inferInstance
  let z := disc.singBase r d₀
  have hz : e.hom.app d₀ z = TopCat.toSSetObj₀Equiv.symm r := by
    apply TopCat.toSSetObj₀Equiv.injective
    rfl
  have hi : e.inv.app d₀ (e.hom.app d₀ z) = z :=
    (e.app d₀).toEquiv.symm_apply_apply z
  change (frameObjects A X J).singNerveMap.app d₀
      (e.inv.app d₀ (TopCat.toSSetObj₀Equiv.symm r)) = _
  rw [← hz, hi]
  exact (frameObjects A X J).singNerveMap_base r d₀

private theorem moving_endpoint (f : C(ULift.{u} I, Frames A X J)) (t : I) :
    endpoint t ≫ movingLeg A X J f =
      SSet.yonedaEquiv.symm ((B A X J).singBase (c X J, f (ULift.up t)) d₀) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, endpoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact moving_vertex A X J (f (ULift.up t))

private theorem arrow_faces (e : (B A X J).Mor) (i : Fin 2) :
    (B A X J).singNerve.δ i (arrowSimplex e) =
      (B A X J).singBase (if i = 1 then (B A X J).src e else (B A X J).tgt e) d₀ := by
  apply (TopCat.toSSetObjEquiv ((B A X J).internalNerve.obj d₀) d₀).injective
  apply ContinuousMap.ext
  intro t
  apply (B A X J).coords_injective 0
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ j.elim0)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  fin_cases i <;> rfl

/-- Descend the actual three pieces and read the two interval maps, edge, and selected frame. -/
theorem descend_frame_path_edge
    (p : Frames A X J) (g : GK (rankOneFactors X J))
    (transport vertical : C(I, Frames A X J))
    (transportClock correctionClock : C(ULift.{u} I, I))
    (hT : transportClock (ULift.up 1) = 1)
    (hV₀ : correctionClock (ULift.up 0) = 0)
    (hV₁ : correctionClock (ULift.up 1) = 1)
    (hjoin : transport 1 = vertical 1) (hact : vertical 0 = actP g p) :
    let forward := movingLeg A X J (transport.comp transportClock)
    let reverse := movingLeg A X J
      ((vertical.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp correctionClock)
    let edge := SSet.yonedaEquiv.symm (correctedFrameSimplex A X J g p)
    ∃ diagram : pathEdgeShape ⟶ (B A X J).singNerve,
      transportIn ≫ diagram = forward ∧
      correctionIn ≫ diagram = reverse ∧
      edgeIn ≫ diagram = edge ∧
      markIn ≫ diagram = SSet.yonedaEquiv.symm ((B A X J).singBase (c X J, p) d₀) := by
  intro forward reverse edge
  let e : (B A X J).Mor := (c X J, frameLabel X J g, p)
  have hsrc : (B A X J).src e = (c X J, actP g p) :=
    (corrected_zero_bar_edge A X J g p).1
  have htgt : (B A X J).tgt e = (c X J, p) :=
    (corrected_zero_bar_edge A X J g p).2
  have first : endpoint 1 ≫ forward = endpoint 0 ≫ reverse := by
    dsimp only [forward, reverse]
    rw [moving_endpoint, moving_endpoint]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hT, hV₀, unitInterval.symm_zero, hjoin]
  let pair := pushout.desc forward reverse first
  have hsource : (SSet.stdSimplex.δ.{u} (1 : Fin 2)) ≫ edge =
      SSet.yonedaEquiv.symm ((B A X J).singBase (c X J, actP g p) d₀) := by
    change _ ≫ SSet.yonedaEquiv.symm (arrowSimplex e) = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, arrow_faces, ite_eq_left rfl, hsrc]
  have second : secondEnd ≫ pair = SSet.stdSimplex.δ.{u} (1 : Fin 2) ≫ edge := by
    rw [secondEnd, Category.assoc, pushout.inr_desc, hsource]
    dsimp only [reverse]
    rw [moving_endpoint]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hV₁, unitInterval.symm_one, hact]
  let diagram := pushout.desc pair edge second
  refine ⟨diagram, ?_, ?_, pushout.inr_desc _ _ _, ?_⟩
  · simp only [transportIn, diagram, pair, Category.assoc, pushout.inl_desc]
  · simp only [correctionIn, diagram, pair, Category.assoc, pushout.inl_desc, pushout.inr_desc]
  · rw [markIn, Category.assoc, pushout.inr_desc]
    change _ ≫ SSet.yonedaEquiv.symm (arrowSimplex e) = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, arrow_faces, htgt]
    rfl

end StableAdams.RankOneFiberDegree.CoconeGluing
