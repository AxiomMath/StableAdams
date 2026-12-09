module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.ChangeOfRank
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.ConnectiveGluedFamily
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
public import StableAdams.AlgebraicTopology.KTheory.BU.SingularColimit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Special
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.FramedFamilyRightImage
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.FramedFamilyStage
import StableAdams.AlgebraicTopology.KTheory.Telescope.LowHomotopyGroup
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.WeakEquivalence
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeUnit
import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.LocalizedStableRange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

private abbrev W (m : ℕ) := (frameAction m).actionCat.singNerve

private theorem framed_positive_rank (m : ℕ) (K : SimplexCategoryᵒᵖ) (x : (W m).obj K) :
    rho2.app K ((frStage 0 m).singNerveMap.app K x) = (m : ℤ) := by
  let f := TopCat.toSSet.map (TopCat.ofHom (stgGC 0 m))
  have e := congrArg (fun a => a.app K x) (frStageK_right 0 m)
  have h := congrArg (fun a => a.app K ((frStage 0 m).singNerveMap.app K x)) frTelMap_rank
  change rho3.app K (frTelMap.app K ((frStage 0 m).singNerveMap.app K x)) = _ at h
  rw [← h]
  change frTelMap.app K ((frStage 0 m).singNerveMap.app K x) =
    f.app K ((rightLeg m).app K x) at e
  rw [e]
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (K.unop.len + 1))) := inferInstance
  rw [rho3_eval _ t]
  change vrank (stgGC 0 m ((TopCat.of (Ginf m)).toSSetObjEquivSet K ((rightLeg m).app K x) t)) = _
  simp [stgGC, vrank_stgT]

set_option maxHeartbeats 1200000 in
private def framedPositiveStage (m : ℕ) : W m ⟶ rfib rho2 (m : ℤ) where
  app K := ↾fun x => ⟨(frStage 0 m).singNerveMap.app K x, framed_positive_rank m K x⟩
  naturality K K' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (frStage 0 m).singNerveMap.app K' ((W m).map θ x) =
      frCat.singNerve.map θ ((frStage 0 m).singNerveMap.app K x)
    exact NatTrans.naturality_apply (frStage 0 m).singNerveMap θ x

private def toStableC : C(Tel, BUst) := ⟨toStable, continuous_toStable⟩

private def forgetRank (m : ℕ) : rfib rho3 (m : ℤ) ⟶ TopCat.toSSet.obj (TopCat.of Tel) where
  app _ := ↾fun x => x.val
  naturality _ _ _ := rfl

private def stageTelToBU (m : ℕ) : rfib rho3 (m : ℤ) ≅ TopCat.toSSet.obj (TopCat.of BUst) where
  hom := forgetRank m ≫ TopCat.toSSet.map (TopCat.ofHom toStableC)
  inv :=
    { app := fun K => ↾fun x => ⟨(TopCat.toSSet.map
        (TopCat.ofHom (ofStableC (m : ℤ)))).app K x, by
        obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (K.unop.len + 1))) := inferInstance
        rw [rho3_eval _ t]
        exact ((fibreStableHomeo (m : ℤ)).symm ((TopCat.of BUst).toSSetObjEquivSet K x t)).property⟩
      naturality := fun K K' θ => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (NatTrans.naturality_apply (TopCat.toSSet.map
          (TopCat.ofHom (ofStableC (m : ℤ)))) θ x) }
  hom_inv_id := by
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    apply (TopCat.of Tel).toSSetObjEquivSet K |>.injective
    ext t
    have h : vrankC ((TopCat.of Tel).toSSetObjEquivSet K x.val t) = (m : ℤ) :=
      (rho3_eval x.val t).symm.trans x.property
    exact (congrArg (fun z => ofStableC z (toStable ((TopCat.of Tel).toSSetObjEquivSet K x.val t)))
      h.symm).trans (ofStable_toStable _)
  inv_hom_id := by
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply (TopCat.of BUst).toSSetObjEquivSet K |>.injective
    ext t
    exact (fibreStableHomeo (m : ℤ)).apply_symm_apply _

private def stageToSInv (m : ℕ) : rfib rho2 (m : ℤ) ⟶ rfib rho1 (m : ℤ) :=
  rfibMap gL rfl _

private def stageToTel (m : ℕ) : rfib rho2 (m : ℤ) ⟶ rfib rho3 (m : ℤ) :=
  rfibMap frTelMap frTelMap_rank _

/-- The framed stage map into the actual virtual classifying space, with rank recorded. -/
def placFramedPositiveStageToVirtual (m : ℕ) : W m ⟶ rfib rho1 (m : ℤ) :=
  framedPositiveStage m ≫ stageToSInv m

/-- The right leg of the framed rank-stage comparison is the ordinary Grassmannian stage. -/
theorem placFramedPositiveStageToVirtual_tel (m : ℕ) :
    framedPositiveStage m ≫ stageToTel m ≫ (stageTelToBU m).hom =
      rightLeg m ≫ TopCat.toSSet.map (TopCat.ofHom (stgSC m)) := by
  have h : framedPositiveStage m ≫ stageToTel m ≫ forgetRank m =
      rightLeg m ≫ TopCat.toSSet.map (TopCat.ofHom (stgGC 0 m)) := by
    rw [← frStageK_right]
    rfl
  change framedPositiveStage m ≫ stageToTel m ≫ forgetRank m ≫
    TopCat.toSSet.map (TopCat.ofHom toStableC) = _
  rw [← Category.assoc (stageToTel m), ← Category.assoc (framedPositiveStage m), h,
    Category.assoc, ← Functor.map_comp]
  rfl

private def forgetSInvRank (m : ℕ) : rfib rho1 (m : ℤ) ⟶
    sContPermCat.toContArrowCat.singNerve where
  app _ := ↾fun x => x.val
  naturality _ _ _ := rfl

/-- The left leg is the strict unit on the same framed positive-rank input. -/
theorem placFramedPositiveStageToVirtual_unit (m : ℕ) :
    placFramedPositiveStageToVirtual m ≫ forgetSInvRank m = yOf m ≫ unitK := by
  rw [yOf_unit]
  rfl

private abbrev unsignedGrade (m : ℕ) := StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne m
private abbrev signedGrade (m : ℕ) := vecMap (Nat.castAddMonoidHom ℤ) _ (unsignedGrade m)

private def rankSInvIso (m : ℕ) :
    fib sRank (FinPt.of 1) (signedGrade m) ≅ rfib rho1 (m : ℤ) :=
  fibSIso (signedGrade m) ≪≫ rfibIso I1 (Iso.hom_inv_id_assoc _ _) _

private def frameAtKGeom (m : ℕ) : W m ⟶ PtSSet.toSSet.obj (KGeom.obj.obj (FinPt.of 1)) :=
  ιW m ≫ leftSig ≫ kgeomOneIso.inv

private theorem frameAtKGeom_unit (m : ℕ) :
    frameAtKGeom m ≫ PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1)) ≫ I1.hom =
      yOf m ≫ unitK := by
  unfold frameAtKGeom yOf unitK
  simp only [Category.assoc]
  rfl

private theorem frameAtKGeom_rank (m : ℕ) (K : SimplexCategoryᵒᵖ) (x : (W m).obj K) :
    rk rankHom ((frameAtKGeom m).app K x) = unsignedGrade m := by
  let z := (frameAtKGeom m).app K x
  have e := congrArg (fun f => f.app K x) (frameAtKGeom_unit m)
  have e' := congrArg (fun f => f.app K x) (placFramedPositiveStageToVirtual_unit m)
  have hSInv := (placFramedPositiveStageToVirtual m).app K x |>.property
  change rho1.app K ((forgetSInvRank m).app K ((placFramedPositiveStageToVirtual m).app K x)) = _ at hSInv
  have h : rho0.app K ((unitOne.app K) z) = (m : ℤ) := by
    have hu : I1.hom.app K (unitOne.app K z) =
        (forgetSInvRank m).app K ((placFramedPositiveStageToVirtual m).app K x) := e.trans e'.symm
    have h' := (congrArg (fun t => rho1.app K t) hu).trans hSInv
    change rho0.app K (I1.inv.app K (I1.hom.app K (unitOne.app K z))) = _ at h'
    rwa [Iso.hom_inv_id_app_apply] at h'
  have hr := congrArg (fun w => w.val (1 : Fin 2))
    (rk_over (Nat.castAddMonoidHom ℤ) unitΓ sRank_unit_triangle (X := FinPt.of 1) (K := K) z)
  change (rk sRank (unitOne.app K z)).val 1 = ((rk rankHom z).val 1 : ℤ) at hr
  change (rk sRank (unitOne.app K z)).val 1 = _ at h
  apply Subtype.ext
  funext t
  fin_cases t
  · exact (rk rankHom z).property
  · exact Int.ofNat_inj.mp (hr.symm.trans h)

def placFrameAtKGeomFibre (m : ℕ) : W m ⟶ fib rankHom (FinPt.of 1) (unsignedGrade m) where
  app K := ↾fun x => ⟨(frameAtKGeom m).app K x, frameAtKGeom_rank m K x⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (NatTrans.naturality_apply (frameAtKGeom m) θ x)

/-- The framed stage maps into the virtual fibre by the actual restriction of the strict unit. -/
theorem placFramedPositiveStageToVirtual_fibre (m : ℕ) :
    placFrameAtKGeomFibre m ≫ fibHomOver (Nat.castAddMonoidHom ℤ) unitΓ sRank_unit_triangle
      (FinPt.of 1) (unsignedGrade m) ≫ (rankSInvIso m).hom = placFramedPositiveStageToVirtual m := by
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
  exact (congrArg (fun f => f.app K x)
    ((frameAtKGeom_unit m).trans (placFramedPositiveStageToVirtual_unit m).symm))


private abbrev pMap (p : ℕ) [Fact p.Prime] {K L : SSet.{0}} (f : K ⟶ L) :=
  (SSet.toTop.map ((pUFunctor p).map f)).hom

private theorem pMap_comp (p : ℕ) [Fact p.Prime] {K L M : SSet.{0}}
    (f : K ⟶ L) (g : L ⟶ M) : pMap p (f ≫ g) = (pMap p g).comp (pMap p f) := by
  change (SSet.toTop.map ((pUFunctor p).map (f ≫ g))).hom = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- The actual framed rank stage detects the higher homotopy group of the
localized virtual component in the full stable range. -/
theorem placFramedPositiveStageToVirtual_pi_bijective (p : ℕ) [Fact p.Prime]
    (m k : ℕ) (hk : k + 2 ≤ 2 * m) (x : (W m) _⦋0⦌) :
    Function.Bijective (homotopyGroupMap (Fin (k + 2))
      (pMap p (placFramedPositiveStageToVirtual m))
      ((SSet.toTop.map ((varthetaNat p).app (W m))).hom (vPt _ x))) := by
  let a := (SSet.toTop.map ((varthetaNat p).app (W m))).hom (vPt _ x)
  let f := framedPositiveStage m
  let r := stageToTel m ≫ (stageTelToBU m).hom
  let s := stageToSInv m
  let g := rightLeg m
  let h := TopCat.toSSet.map (TopCat.ofHom (stgSC m))
  have hr : SSetW.IsWeakEquivalence r :=
    (rfibMap_weak frTelMap frTelMap_rank frZigzag_weak.1 (m : ℤ)).comp
      (SSetW.isWeakEquivalence_of_isIso (stageTelToBU m).hom)
  have hs : SSetW.IsWeakEquivalence s := rfibMap_weak gL rfl frZigzag_weak.2 (m : ℤ)
  have hg := weak_pU_map p g (classifyingComparison m).2
  have hu : pMap p g a = (SSet.toTop.map ((varthetaNat p).app _)).hom (vPt _ (g.app _ x)) := by
    have e := congrArg SSet.toTop.map ((varthetaNat p).naturality g)
    rw [Functor.map_comp, Functor.map_comp] at e
    have ee := congrArg (fun z => z (vPt (W m) x)) e
    change _ = _ at ee
    exact ee.symm.trans (congrArg (SSet.toTop.map ((varthetaNat p).app _)).hom (vPt_natural g x))
  have hh := placLocalizedGrassmannianStage_pi_bijective p m k hk (g.app _ x)
  have hh' : Function.Bijective (homotopyGroupMap (Fin (k + 2)) (pMap p h) (pMap p g a)) :=
    (congrArg (fun t => Function.Bijective (homotopyGroupMap (Fin (k + 2)) (pMap p h) t))
      hu).mpr hh
  have hb := hh'.comp (hg.2 (k + 1) a)
  rw [← homotopyGroupMap_comp] at hb
  have e : (pMap p h).comp (pMap p g) = (pMap p r).comp (pMap p f) := by
    rw [← pMap_comp, ← pMap_comp, placFramedPositiveStageToVirtual_tel m]
  have htransport := congrArg
    (fun u => Function.Bijective (homotopyGroupMap (Fin (k + 2)) u a)) e
  have hfr := htransport.mp hb
  rw [homotopyGroupMap_comp] at hfr
  have hf := (Function.Bijective.of_comp_iff' ((weak_pU_map p r hr).2 (k + 1) (pMap p f a)) _).1 hfr
  change Function.Bijective (homotopyGroupMap (Fin (k + 2)) (pMap p (f ≫ s)) a)
  have hg' := ((weak_pU_map p s hs).2 (k + 1) (pMap p f a)).comp hf
  rw [← homotopyGroupMap_comp] at hg'
  exact (congrArg (fun u => Function.Bijective (homotopyGroupMap (Fin (k + 2)) u a))
    (pMap_comp p f s)).mpr hg'

/-- The localized restriction of the strict unit detects the virtual homotopy group at a framed stage vertex. -/
theorem placLocalizedVirtualUnit_pi_surjective (p : ℕ) [Fact p.Prime] (m k : ℕ)
    (hk : k + 2 ≤ 2 * m) (x : (W m) _⦋0⦌) :
    Function.Surjective (homotopyGroupMap (Fin (k + 2)) (pMap p
      (fibHomOver (Nat.castAddMonoidHom ℤ) unitΓ sRank_unit_triangle (FinPt.of 1) (unsignedGrade m)))
      (pMap p (placFrameAtKGeomFibre m)
        ((SSet.toTop.map ((varthetaNat p).app (W m))).hom (vPt _ x)))) := by
  let a := (SSet.toTop.map ((varthetaNat p).app (W m))).hom (vPt _ x)
  let f := placFrameAtKGeomFibre m
  let u := fibHomOver (Nat.castAddMonoidHom ℤ) unitΓ sRank_unit_triangle (FinPt.of 1) (unsignedGrade m)
  let e := (rankSInvIso m).hom
  have hl : pMap p (placFramedPositiveStageToVirtual m) =
      (pMap p e).comp ((pMap p u).comp (pMap p f)) := by
    rw [← pMap_comp, ← pMap_comp, Category.assoc, placFramedPositiveStageToVirtual_fibre]
  have hb := (congrArg (fun v => Function.Bijective (homotopyGroupMap (Fin (k + 2)) v a))
    hl).mp (placFramedPositiveStageToVirtual_pi_bijective p m k hk x)
  rw [homotopyGroupMap_comp, homotopyGroupMap_comp] at hb
  have he := (SSetW.isWeakEquivalence_of_isIso ((pUFunctor p).map e)).2 (k + 1)
    ((pMap p u) (pMap p f a))
  exact Function.Surjective.of_comp ((Function.Bijective.of_comp_iff' he _).1 hb).surjective

end StableAdams.PLocalStableAdamsConjecture
