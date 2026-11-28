module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagCommaIndex
public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependVertex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification.CommaRect

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem arrowMk_comp_eqToHom {C : Type u} [SmallCategory C] {x y y' : C}
    (f : x ⟶ y) (h : y = y') : Arrow.mk (f ≫ eqToHom h) = Arrow.mk f := by
  subst y'
  simp

private theorem arrowMk_transport {C : Type u} [SmallCategory C] {x y x' y' : C}
    {a : x ⟶ y} {b : x' ⟶ y'} (h : Arrow.mk a = Arrow.mk b) (hx : x = x') (hy : y' = y) :
    a = eqToHom hx ≫ b ≫ eqToHom hy := by
  obtain ⟨_, _, hw⟩ := (Arrow.mk_eq_mk_iff a b).mp h
  exact hw

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B)
    (b : B) {x : CostructuredArrow (firstTag π) b} (z : FirstCommaOver π b x)

theorem firstCommaStartArrow_edge :
    Arrow.mk ((Over.forget b).map (firstCommaStartArrow π b z)) =
      Arrow.mk ((π.app x.left.objDown.1 x.left.objDown.2).map
        (homOfLE (Fin.zero_le ((firstCommaIndex π b z).toOrderHom 0)))) := by
  let g := z.hom.left ≫ eqToHom (firstCommaFunctor_left π b z.right)
  have hg : g.down.hom.unop = firstCommaIndex π b z := by
    apply Quiver.Hom.op_inj
    change (simplexDimension K).map g = _
    rw [show g = _ from rfl, Functor.map_comp, eqToHom_map]
    change _ = _ ≫ (firstCommaDimension π b).hom.app z.right
    unfold firstCommaDimension
    simp only [eqToIso.hom, eqToHom_app]
    rfl
  have hl : Arrow.mk ((Over.forget b).map (firstCommaStartArrow π b z)) =
      Arrow.mk ((firstTag π).map z.hom.left) := by
    unfold firstCommaStartArrow
    rw [Functor.map_comp, eqToHom_map]
    exact arrowMk_comp_eqToHom _ _
  have hr : Arrow.mk ((firstTag π).map g) = Arrow.mk ((firstTag π).map z.hom.left) := by
    dsimp only [g]
    rw [Functor.map_comp, eqToHom_map]
    exact arrowMk_comp_eqToHom _ _
  exact hl.trans (hr.symm.trans ((firstTag_arrow π g).trans (by rw [hg]; rfl)))

abbrev commaPrependOver : ComposableArrows (Over b) (z.right.objDown.1.unop.len + 1) :=
  ((pullback.snd π (fgt b)).app z.right.objDown.1 z.right.objDown.2).precomp
    (firstCommaStartArrow π b z)

theorem commaPrependOver_forget :
    commaPrependOver π b z ⋙ Over.forget b =
      (SimplexCategory.toCat.map (prependZero (firstCommaIndex π b z))).toFunctor ⋙
        π.app x.left.objDown.1 x.left.objDown.2 := by
  let D := π.app x.left.objDown.1 x.left.objDown.2
  let θ := firstCommaIndex π b z
  let U := (pullback.snd π (fgt b)).app z.right.objDown.1 z.right.objDown.2
  have hOld : U ⋙ Over.forget b = (SimplexCategory.toCat.map θ).toFunctor ⋙ D := by
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := π) (g := fgt b)) z.right.objDown.1) z.right.objDown.2
    exact hc.symm.trans ((congrArg (fun e => π.app z.right.objDown.1 e)
      (firstCommaProjection_restriction π b z)).symm.trans
      (NatTrans.naturality_apply π θ.op x.left.objDown.2))
  let V := (SimplexCategory.toCat.map (prependZero θ)).toFunctor ⋙ D
  have hTail : ComposableArrows.δ₀ V = (SimplexCategory.toCat.map θ).toFunctor ⋙ D := by
    change (SimplexCategory.toCat.map (SimplexCategory.δ 0 ≫ prependZero θ)).toFunctor ⋙ D = _
    rw [succ_prependZero]
  exact ComposableArrows.ext_succ (firstTag_obj_eq π x.left) (hOld.trans hTail.symm)
    (arrowMk_transport (firstCommaStartArrow_edge π b z) _ (CategoryTheory.Functor.congr_obj (hOld.trans hTail.symm).symm 0))

end StableAdams.EvenPicardSpectrum.MayRectification
