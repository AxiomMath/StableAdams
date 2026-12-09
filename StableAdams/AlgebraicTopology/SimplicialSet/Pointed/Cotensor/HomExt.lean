module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem ptCotensor_hom_ext {L : SSet.{0}} {A C : PtSSet.{0}} (f g : A ⟶ ptCotensor L C)
    (h : ∀ (U : SimplexCategoryᵒᵖ) (x : A.obj U) (t : (plus.obj L).obj U),
      (((f.app U).toFun x).app U (𝟙 _)).toFun t = (((g.app U).toFun x).app U (𝟙 _)).toFun t) :
    f = g := by
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext x
  apply MapFam.ext
  funext V α
  apply Pointed.Hom.ext
  funext t
  have hf := congrArg
    (fun M : MapFam (plus.obj L) C V.unop ↦ (M.app V (𝟙 _)).toFun t)
    (app_naturality_toFun f α.op x)
  have hg := congrArg
    (fun M : MapFam (plus.obj L) C V.unop ↦ (M.app V (𝟙 _)).toFun t)
    (app_naturality_toFun g α.op x)
  change (((f.app V).toFun ((A.map α.op).toFun x)).app V (𝟙 _)).toFun t =
    (((f.app U).toFun x).app V (𝟙 _ ≫ α)).toFun t at hf
  change (((g.app V).toFun ((A.map α.op).toFun x)).app V (𝟙 _)).toFun t =
    (((g.app U).toFun x).app V (𝟙 _ ≫ α)).toFun t at hg
  rw [Category.id_comp] at hf hg
  exact hf.symm.trans ((h V ((A.map α.op).toFun x) t).trans hg)

abbrev rightUnitFold (A : PtSSet.{0}) : smash A ptS0 ⟶ A :=
  smashSwap A ptS0 ≫ (unitorS0 A).inv

theorem orderedAction_singleton_identity (L : SSet.{0}) (A : PtSSet.{0}) :
    orderedAction (xs := [A])
      (smashMap (𝟙 _) (rightUnitFold A) ≫ ignoreFamilyParameter L A) =
      rightUnitFold (ptCotensor L A) := by
  apply ptCotensor_hom_ext
  intro U x t
  obtain ⟨f, b, rfl⟩ := PointedSmash.mk_surjective x
  refine (orderedAction_apply (xs := [A])
    (smashMap (𝟙 _) (rightUnitFold A) ≫ ignoreFamilyParameter L A) U t
    (PointedSmash.mk f b)).trans ?_
  rcases (show ULift.{0} Bool from b) with ⟨b⟩
  cases b
  · cases t <;> rfl
  · cases t
    · exact ((f.app U (𝟙 _)).map_point).symm
    · rfl

end StableAdams.EvenPicardSpectrum.MayRectification
