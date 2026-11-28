module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependChain
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification.CommaRect

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private theorem overChain_ext_last {B : Type u} [SmallCategory B] {b : B} {m : ℕ}
    (d d' : ComposableArrows (Over b) m) (h : d ⋙ Over.forget b = d' ⋙ Over.forget b)
    (hl : d.obj (Fin.last m) = d'.obj (Fin.last m)) : d = d' := by
  have hw := Over.w (eqToHom hl)
  rw [Over.eqToHom_left] at hw
  have hb : eqToHom (congrArg (fun T => T.obj (Fin.last m)) h.symm) ≫
      (d.obj (Fin.last m)).hom = (d'.obj (Fin.last m)).hom := by
    rw [← hw, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact (eq_overChain d).trans ((overChain_congr h (d.obj (Fin.last m)).hom).trans
    ((congrArg (overChain (d' ⋙ Over.forget b)) hb).trans (eq_overChain d').symm))

theorem commaPrependOver_naturality {K : SSet.{u}} {B : Type u} [SmallCategory B]
    (π : K ⟶ nerve B) (b : B) {x : CostructuredArrow (firstTag π) b}
    {z z' : FirstCommaOver π b x} (f : z ⟶ z') :
    (SimplexCategory.toCat.map (extendZero ((simplexDimension (LB π b)).map f.right).unop)).toFunctor ⋙
      commaPrependOver π b z = commaPrependOver π b z' := by
  let φ := ((simplexDimension (LB π b)).map f.right).unop
  let T := (SimplexCategory.toCat.map (extendZero φ)).toFunctor
  apply overChain_ext_last (T ⋙ commaPrependOver π b z) (commaPrependOver π b z')
  · let D := π.app x.left.objDown.1 x.left.objDown.2
    have hi := (extendZero_prependZero φ (firstCommaIndex π b z)).trans
      (congrArg prependZero (firstCommaIndex_natural π b f))
    have he := congrArg (fun ψ => (SimplexCategory.toCat.map ψ).toFunctor ⋙ D) hi
    exact (congrArg (fun U => T ⋙ U) (commaPrependOver_forget π b z)).trans
      (he.trans (commaPrependOver_forget π b z').symm)
  · let R := pullback.snd π (fgt b)
    have h := NatTrans.naturality_apply R φ.op z.right.objDown.2
    change R.app _ ((LB π b).map f.right.down.hom z.right.objDown.2) =
      (SimplexCategory.toCat.map φ).toFunctor ⋙ R.app _ z.right.objDown.2 at h
    rw [Functor.Elements.Hom.map_val f.right.down] at h
    exact congrArg (fun U => U.obj (Fin.last z'.right.objDown.1.unop.len)) h.symm

end StableAdams.EvenPicardSpectrum.MayRectification
