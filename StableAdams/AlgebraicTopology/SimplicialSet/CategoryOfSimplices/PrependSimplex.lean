module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependChain
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.SectionedFibrationClassification.CommaRect Simplicial

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u
variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B) (b : B)

section
variable {n : ℕ} (a : K _⦋n⦌) (c : ComposableArrows (Over b) n)
    (h : π.app (op ⦋n⦌) a = c ⋙ Over.forget b)

def literalCommaSimplex : LB π b _⦋n⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm c) (by
    rw [SSet.yonedaEquiv_symm_comp a π, SSet.yonedaEquiv_symm_comp c (fgt b)]
    exact congrArg SSet.yonedaEquiv.symm h))

theorem literalCommaSimplex_fst :
    (pullback.fst π (fgt b)).app (op ⦋n⦌) (literalCommaSimplex π b a c h) = a := by
  unfold literalCommaSimplex
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem literalCommaSimplex_snd :
    (pullback.snd π (fgt b)).app (op ⦋n⦌) (literalCommaSimplex π b a c h) = c := by
  unfold literalCommaSimplex
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact SSet.yonedaEquiv.apply_symm_apply (show (nerve (Over b)) _⦋n⦌ from c)
end

variable {x : CostructuredArrow (firstTag π) b} (z : FirstCommaOver π b x)

abbrev commaPrependBase := K.map (prependZero (firstCommaIndex π b z)).op (ULiftHom.objDown x.left).2

def commaPrependSimplex : LB π b _⦋(ULiftHom.objDown z.right).1.unop.len + 1⦌ :=
  literalCommaSimplex π b (commaPrependBase π b z) (commaPrependOver π b z) (by
    exact (π.naturality_apply (prependZero (firstCommaIndex π b z)).op _).trans
      (commaPrependOver_forget π b z).symm)

theorem commaPrependSimplex_fst :
    (pullback.fst π (fgt b)).app _ (commaPrependSimplex π b z) = commaPrependBase π b z :=
  literalCommaSimplex_fst _ _ _ _ _

theorem commaPrependSimplex_snd :
    (pullback.snd π (fgt b)).app _ (commaPrependSimplex π b z) = commaPrependOver π b z :=
  literalCommaSimplex_snd _ _ _ _ _

theorem commaPrependSimplex_tail :
    (LB π b).map (SimplexCategory.δ 0).op (commaPrependSimplex π b z) =
      (ULiftHom.objDown z.right).2 := by
  apply ext_simplex π
  · rw [NatTrans.naturality_apply, commaPrependSimplex_fst]
    let θ := firstCommaIndex π b z
    exact (K.map_comp_apply (prependZero θ).op (SimplexCategory.δ 0).op _).symm.trans
      ((congrArg (fun f => K.map f (ULiftHom.objDown x.left).2)
        (congrArg Quiver.Hom.op (succ_prependZero θ))).trans (firstCommaProjection_restriction π b z))
  · rw [NatTrans.naturality_apply, commaPrependSimplex_snd]
    exact ComposableArrows.precomp_δ₀ _ (firstCommaStartArrow π b z)

end StableAdams.EvenPicardSpectrum.MayRectification
