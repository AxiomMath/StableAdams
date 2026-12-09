module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Doubling
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev value {A B : GammaSpace.{1}} (f : A ⟶ B) (S : FinPt) (K : SimplexCategoryᵒᵖ) :=
  ((f.hom.app S).app K).toFun

private theorem value_simplex {A B : GammaSpace.{1}} (f : A ⟶ B) (S : FinPt)
    {K K' : SimplexCategoryᵒᵖ} (t : K ⟶ K') (x : (A.obj.obj S).obj K) :
    value f S K' (((A.obj.obj S).map t).toFun x) =
      ((B.obj.obj S).map t).toFun (value f S K x) :=
  congrFun (congrArg Pointed.Hom.toFun ((f.hom.app S).naturality t)) x

private theorem value_arity {A B : GammaSpace.{1}} (f : A ⟶ B) {S T : FinPt}
    (g : S ⟶ T) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj S).obj K) :
    value f T K (((A.obj.map g).app K).toFun x) =
      ((B.obj.map g).app K).toFun (value f S K x) :=
  congrArg (fun m ↦ (m.app K).toFun x) (f.hom.naturality g)

variable {A B : GammaSpace.{1}} (f : A ⟶ B) (d : B ⟶ B)
  (hd : ∀ S K, Function.Injective (value d S K))
  (hf : ∀ S K (x : (A.obj.obj S).obj K), ∃ y, value d S K y = value f S K x)

private def factorValue (S : FinPt) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj S).obj K) :=
  (hf S K x).choose

private theorem factorValue_image (S : FinPt) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj S).obj K) :
    value d S K (factorValue f d hf S K x) = value f S K x :=
  (hf S K x).choose_spec

def gammaRangeFactor : A ⟶ B :=
  ObjectProperty.homMk
    { app S :=
        { app K := ⟨factorValue f d hf S K, by
            apply hd S K
            exact (factorValue_image f d hf S K _).trans
              ((((f.hom.app S).app K).map_point).trans (((d.hom.app S).app K).map_point).symm)⟩
          naturality K K' t := Pointed.Hom.ext (funext fun x ↦ by
            apply hd S K'
            exact (factorValue_image f d hf S K' _).trans
              ((value_simplex f S t x).trans
                ((congrArg (((B.obj.obj S).map t).toFun) (factorValue_image f d hf S K x)).symm.trans
                  (value_simplex d S t (factorValue f d hf S K x)).symm))) }
      naturality S T g := NatTrans.ext (funext fun K ↦ Pointed.Hom.ext (funext fun x ↦ by
        apply hd T K
        exact (factorValue_image f d hf T K _).trans
          ((value_arity f g K x).trans
            ((congrArg (((B.obj.map g).app K).toFun) (factorValue_image f d hf S K x)).symm.trans
              (value_arity d g K (factorValue f d hf S K x)).symm)))) }

theorem gammaRangeFactor_comp : gammaRangeFactor f d hd hf ≫ d = f := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S ↦ ?_))
  exact NatTrans.ext (funext fun K ↦ Pointed.Hom.ext
    (funext fun x ↦ factorValue_image f d hf S K x))

theorem rankCoordinates_even_of_vertices (f : A ⟶ rankGammaTarget)
    (h : ∀ x : (A.obj.obj (FinPt.of 1)).obj (op ⦋0⦌),
      IsEvenRank (Additive.toMul ((value f (FinPt.of 1) (op ⦋0⦌) x).1 1)))
    (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj (FinPt.of n)).obj K) (i : Fin n) :
    IsEvenRank (Additive.toMul ((value f (FinPt.of n) K x).1 i.succ)) := by
  let g := FinPt.proj n i
  let t : K ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ K.unop 0).op
  let y := ((A.obj.map g).app K).toFun x
  let z := ((A.obj.obj (FinPt.of 1)).map t).toFun y
  have h0 : value f (FinPt.of 1) (op ⦋0⦌) z = value f (FinPt.of 1) K y :=
    value_simplex f (FinPt.of 1) t y
  have h1 : value f (FinPt.of 1) K y = push g (value f (FinPt.of n) K x) :=
    value_arity f g K x
  have he := (congrArg (fun b : RankVec (FinPt.of 1) ↦ Additive.toMul (b.1 1)) (h0.trans h1)).trans
    (congrArg Additive.toMul (push_proj_one (Additive RankGroup) n i (value f (FinPt.of n) K x)))
  exact he ▸ h z

end StableAdams.EvenPicardSpectrum.MayRectification
