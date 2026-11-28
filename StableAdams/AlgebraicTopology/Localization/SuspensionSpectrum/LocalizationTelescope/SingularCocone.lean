module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Functor
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import StableAdams.Topology.FiberBundle.Join.Circle
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.CellAttachment
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

namespace StableAdams.LocalizationTelescopeStages


local instance (X : PtCat.{0}) : TopologicalSpace X.carrier := (X : PtSp.{0}).top

def singular : PtCat.{0} ⥤ PointedSSet.{0} where
  obj X := sT (TopCat.of X.carrier) X.base
  map f := ptMap (pointSingMap (TopCat.ofHom f.toFun) f.map_base)
  map_id X := by
    apply Under.UnderMorphism.ext
    exact TopCat.toSSet.map_id _
  map_comp f g := by
    apply Under.UnderMorphism.ext
    exact TopCat.toSSet.map_comp (TopCat.ofHom f.toFun) (TopCat.ofHom g.toFun)

variable (S : Submonoid ℤ) (X : PtSp.{0})

theorem stageEmb_base {r t : ℕ} (h : r ≤ t) :
    embC (stageIncl S X) h (stageSp S X r).base = (stageSp S X t).base := by
  apply (isClosedEmbedding_lsStage S X t).injective
  exact (stage_emb (stageIncl S X) h _).trans
    ((lsStage_base S X r).trans (lsStage_base S X t).symm)

def stages : ℕ ⥤ PtCat.{0} where
  obj r := PtCat.of (stageSp S X r)
  map f := ⟨embC (stageIncl S X) (leOfHom f), stageEmb_base S X (leOfHom f)⟩
  map_id r := by
    apply PtCat.hom_ext
    exact ContinuousMap.ext fun x ↦ emb_self (stageIncl S X) x
  map_comp f g := by
    apply PtCat.hom_ext
    exact ContinuousMap.ext fun x ↦ emb_trans (stageIncl S X) (leOfHom f) (leOfHom g) x

def stageCocone : Cocone (stages S X) where
  pt := PtCat.of (lsPt S X)
  ι :=
    { app r := lsStageHom S X r
      naturality := by
        intro r t f
        apply PtCat.hom_ext
        exact ContinuousMap.ext fun x ↦ stage_emb (stageIncl S X) (leOfHom f) x }

abbrev stageSing : ℕ ⥤ PointedSSet.{0} := stages S X ⋙ singular

def stageSingCocone : Cocone (stageSing S X) := singular.mapCocone (stageCocone S X)

theorem stageSing_obj (r : ℕ) :
    (stageSing S X).obj r =
      sT (TopCat.of (Xr S X r)) (stageSp S X r).base := rfl

theorem stageSing_map_right {r t : ℕ} (f : r ⟶ t) :
    ((stageSing S X).map f).right =
      TopCat.toSSet.map (TopCat.ofHom (embC (stageIncl S X) (leOfHom f))) := rfl


theorem stageSing_map_succ (r : ℕ) :
    (stageSing S X).map (homOfLE (Nat.le_succ r)) =
      ptMap (pointSingMap (TopCat.ofHom (stageIncl S X r)) (stageIncl_base S X r)) := by
  apply Under.UnderMorphism.ext
  change TopCat.toSSet.map (TopCat.ofHom (embC (stageIncl S X) (Nat.le_succ r))) = _
  apply congrArg TopCat.toSSet.map
  apply TopCat.hom_ext
  exact ContinuousMap.ext fun x ↦ emb_one (stageIncl S X) _ x

theorem stageSing_leg_right (r : ℕ) :
    ((stageSingCocone S X).ι.app r).right =
      TopCat.toSSet.map (TopCat.ofHom (lsStage S X r)) := rfl

theorem stageSing_leg_zero :
    (stageSingCocone S X).ι.app 0 =
      ptMap (pointSingMap (TopCat.ofHom (eta S X)) (eta_base S X)) := rfl

abbrev sEq (Y : PtSp.{0}) (n : SimplexCategoryᵒᵖ) :
    (sT (TopCat.of Y.carrier) Y.base).right.obj n ≃
      C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y.carrier) :=
  (TopCat.of Y.carrier).toSSetObjEquivSet n

theorem sEq_map {Y Z : PtCat.{0}} (f : Y ⟶ Z) (n : SimplexCategoryᵒᵖ)
    (a : (singular.obj Y).right.obj n) :
    sEq Z n ((singular.map f).right.app n a) = f.toFun.comp (sEq Y n a) := rfl

theorem stageSing_leg_apply (r : ℕ) (n : SimplexCategoryᵒᵖ)
    (a : ((stageSing S X).obj r).right.obj n) :
    sEq (lsPt S X) n (((stageSingCocone S X).ι.app r).right.app n a) =
      (lsStage S X r).comp (sEq (stageSp S X r) n a) := rfl

def stageSingLevel_isColimit (n : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation _ _).obj n).mapCocone
      ((Under.forget _).mapCocone (stageSingCocone S X))) := by
  refine Types.FilteredColimit.isColimitOf _ _ (fun x ↦ ?_) (fun i j xi xj h ↦ ?_)
  · obtain ⟨r, g, hg⟩ := exists_factor_lsStage S X
      (sEq (lsPt S X) n x)
    refine ⟨r, (sEq (stageSp S X r) n).symm g, ?_⟩
    change x = ((stageSingCocone S X).ι.app r).right.app n
      ((sEq (stageSp S X r) n).symm g)
    apply (sEq (lsPt S X) n).injective
    have hmap := stageSing_leg_apply S X r n ((sEq (stageSp S X r) n).symm g)
    have he := congrArg (fun a ↦ (lsStage S X r).comp a)
      ((sEq (stageSp S X r) n).apply_symm_apply g)
    exact hg.symm.trans (hmap.trans he).symm
  · change ((stageSingCocone S X).ι.app i).right.app n xi =
      ((stageSingCocone S X).ι.app j).right.app n xj at h
    have h' := congrArg (sEq (lsPt S X) n) h
    refine ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j), ?_⟩
    apply (sEq (stageSp S X (max i j)) n).injective
    ext t
    apply (isClosedEmbedding_lsStage S X (max i j)).injective
    change lsStage S X (max i j)
        (embC (stageIncl S X) (le_max_left i j)
          (sEq (stageSp S X i) n xi t)) =
      lsStage S X (max i j)
        (embC (stageIncl S X) (le_max_right i j)
          (sEq (stageSp S X j) n xj t))
    rw [show ∀ (a : Xr S X i), lsStage S X (max i j)
        (embC (stageIncl S X) (le_max_left i j) a) = lsStage S X i a
      from fun a ↦ stage_emb (stageIncl S X) _ a]
    rw [show ∀ (a : Xr S X j), lsStage S X (max i j)
        (embC (stageIncl S X) (le_max_right i j) a) = lsStage S X j a
      from fun a ↦ stage_emb (stageIncl S X) _ a]
    exact congrArg (fun f : C(_, LS S X) ↦ f t) h'

def stageSing_isColimit : IsColimit (stageSingCocone S X) :=
  isColimitOfReflects (Under.forget _)
    (evaluationJointlyReflectsColimits _ fun n ↦ stageSingLevel_isColimit S X n)

end StableAdams.LocalizationTelescopeStages
