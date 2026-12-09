module

import all StableAdams.AlgebraicTopology.Picard.Even.RankPullback.StableEquivalence
public import StableAdams.AlgebraicTopology.Picard.Even.ZeroSpace
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FundamentalGroupBijective

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.SectionedFibrationClassification
open private strictEvenRank_nabla_omega from StableAdams.AlgebraicTopology.Picard.Even.RankPullback.StableEquivalence

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

variable (p : ℕ) [Fact p.Prime]

private abbrev D := selfEqRankBarSubdivision p 1
private abbrev mark := selfEqRankBarSubdivisionMark p 1
private abbrev stage := selfEqRankBarSubdivisionCoreStage p 1
private abbrev ambient := originalPicardCoreDegreeFiberToAmbient p 2
private abbrev rankOne : ULift.{1} ℤ := ULift.up 1
private abbrev evenChart := (strictEvenRankUnaryFiber_ambientIso p rankOne).inv
private abbrev fromUnary :
    strictEvenRankUnary p ⟶ PtSSet.toSSet.obj ((strictEvenRankGamma p).nabla.E 0) :=
  PtSSet.toSSet.map ((strictEvenRankGamma p).nablaZeroIso.inv)
private abbrev compare := PtSSet.toSSet.map ((strictEvenRankComparison p).f 0)

/-- The actual lower comparison of the rank-one sphere bar to the even Picard space. -/
def placRankOneSphereBarToEvenPicardSimplicial : D p ⟶ evenPicardSpace p :=
  stage p ≫ ambient p ≫ evenChart p ≫ strictEvenRankUnaryFiberInclusion p rankOne ≫
    fromUnary p ≫ compare p

/-- Realized lower comparison, using the subdivision of the marked sphere self-equivalence bar. -/
def placRankOneSphereBarToEvenPicard :=
  (SSet.toTop.map (placRankOneSphereBarToEvenPicardSimplicial p)).hom

private theorem halfRankInclusion_piOne (i : ULift.{1} ℤ)
    (z : SSet.toTop.obj (strictEvenRankUnaryFiber p i)) :
    Function.Bijective
      (homotopyGroupMap (Fin 1) (SSet.toTop.map (strictEvenRankUnaryFiberInclusion p i)).hom z) := by
  let X := strictEvenRankUnaryFiber p
  let E := (asIso (realizationSigmaHom X)) ≪≫
    SSet.toTop.mapIso (sigmaIsoSigmaSSet X ≪≫ strictEvenRankUnaryIso p)
  let m := (ContinuousMap.sigmaMk (X := fun j => SSet.toTop.obj (X j)) i)
  have heq : (SSet.toTop.map (strictEvenRankUnaryFiberInclusion p i)).hom =
      E.hom.hom.comp m := by
    apply ContinuousMap.ext
    intro y
    change (SSet.toTop.map (strictEvenRankUnaryFiberInclusion p i)) y =
      (SSet.toTop.map ((sigmaIsoSigmaSSet X).hom ≫ (strictEvenRankUnaryIso p).hom))
        (realizationSigmaHom X ⟨i, y⟩)
    rw [realizationSigmaHom_apply, ← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp,
      ← Category.assoc, ι_sigmaIsoSigmaSSet_hom]
    rfl
  rw [heq, homotopyGroupMap_comp]
  exact ((IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso E)).2 0 (m z)).comp
    (bijective_homotopyGroupMap_sigmaMk (T := fun j => SSet.toTop.obj (X j)) (Fin 1) i z)

private theorem compare_weak : SSetW.IsWeakEquivalence (compare p) := by
  have h := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence
    (strictEvenRank_nabla_omega p) (evenPicard_kanOmega p).1
    (strictEvenRankComparison p)).mp (strictEvenRankComparison_stable p)
  exact h 0

private theorem comp_piOne {X Y Z : SSet.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : SSet.toTop.obj X)
    (hf : Function.Bijective (homotopyGroupMap (Fin 1) (SSet.toTop.map f).hom x))
    (hg : Function.Bijective (homotopyGroupMap (Fin 1) (SSet.toTop.map g).hom ((SSet.toTop.map f).hom x))) :
    Function.Bijective (homotopyGroupMap (Fin 1) (SSet.toTop.map (f ≫ g)).hom x) := by
  rw [SimpWeak.toTop_comp_hom, homotopyGroupMap_comp]
  exact hg.comp hf

private theorem sphereBarToEven_homotopyPiOne :
    Function.Bijective (homotopyGroupMap (Fin 1) (placRankOneSphereBarToEvenPicard p) (mark p)) := by
  have hstage := originalMayDegreeFiberStage_piOne p 0
  rw [realVertexMapPi, bijective_hgMap_iff] at hstage
  change Function.Bijective (homotopyGroupMap (Fin 1) (SSet.toTop.map
    (stage p ≫ ambient p ≫ evenChart p ≫ strictEvenRankUnaryFiberInclusion p rankOne ≫
      fromUnary p ≫ compare p)).hom (mark p))
  refine comp_piOne (stage p) _ _ hstage (comp_piOne (ambient p) _ _ ?_ ?_)
  · exact (originalPicardCoreDegreeFiberToAmbient_weak p 2).2 0 _
  refine comp_piOne (evenChart p) _ _ ?_ ?_
  · exact (SSetW.isWeakEquivalence_of_isIso (evenChart p)).2 0 _
  refine comp_piOne (strictEvenRankUnaryFiberInclusion p rankOne) _ _ ?_ ?_
  · exact halfRankInclusion_piOne p rankOne _
  exact comp_piOne (fromUnary p) (compare p) _
    ((SSetW.isWeakEquivalence_of_isIso (fromUnary p)).2 0 _) ((compare_weak p).2 0 _)

/-- The lower comparison is an isomorphism on ordinary fundamental groups at the actual mark. -/
theorem placRankOneSphereBarToEvenPicard_onPiOne_bijective :
    Function.Bijective (FundamentalGroup.map (placRankOneSphereBarToEvenPicard p) (mark p)) := by
  let f := placRankOneSphereBarToEvenPicard p
  let x := mark p
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup (x := x)
  let d := HomotopyGroup.pi1MulEquivFundamentalGroup (x := f x)
  have h (a : HomotopyGroup (Fin 1) _ x) :
      FundamentalGroup.map f x (e a) = d (homotopyGroupMap (Fin 1) f x a) := by
    induction a using Quotient.inductionOn with
    | h a => rfl
  have eq : FundamentalGroup.map f x = d ∘ homotopyGroupMap (Fin 1) f x ∘ e.symm := by
    funext a
    obtain ⟨b, rfl⟩ := e.surjective a
    exact (h b).trans (congrArg (fun c => d (homotopyGroupMap (Fin 1) f x c)) (e.symm_apply_apply b).symm)
  rw [eq]
  exact d.bijective.comp ((sphereBarToEven_homotopyPiOne p).comp e.symm.bijective)

end StableAdams.PLocalStableAdamsConjecture
