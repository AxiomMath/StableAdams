module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashAssociator
public import StableAdams.CategoryTheory.Extensive.PullbackAlongCoproduct
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of finite coproducts

In a finitary
extensive category, the coproduct of two pullback squares over the same base map is a pullback
square (pullbacks preserve finite coproducts).
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

/-- The coproduct injections pull back along a coproduct of maps. -/
lemma isPullback_inl_coprodMap {X Y X' Y' : C} (gX : X' ⟶ X) (gY : Y' ⟶ Y) :
    IsPullback coprod.inl gX (coprod.map gX gY) coprod.inl :=
  (((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod X Y)))
    (BinaryCofan.mk (coprod.inl : X' ⟶ X' ⨿ Y') coprod.inr) gX gY (coprod.map gX gY)
    (coprod.inl_map _ _).symm (coprod.inr_map _ _).symm |>.mp ⟨coprodIsCoprod X' Y'⟩).1

lemma isPullback_inr_coprodMap {X Y X' Y' : C} (gX : X' ⟶ X) (gY : Y' ⟶ Y) :
    IsPullback coprod.inr gY (coprod.map gX gY) coprod.inr :=
  (((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod X Y)))
    (BinaryCofan.mk (coprod.inl : X' ⟶ X' ⨿ Y') coprod.inr) gX gY (coprod.map gX gY)
    (coprod.inl_map _ _).symm (coprod.inr_map _ _).symm |>.mp ⟨coprodIsCoprod X' Y'⟩).2

section coprodPb

variable {B B' X Y X' Y' : C} {pX : X ⟶ B} {pY : Y ⟶ B} {pX' : X' ⟶ B'}
    {pY' : Y' ⟶ B'} {gX : X' ⟶ X} {gY : Y' ⟶ Y} {b : B' ⟶ B} (hX : IsPullback gX pX' pX b)
    (hY : IsPullback gY pY' pY b) {T : C} (u : T ⟶ X ⨿ Y) (v : T ⟶ B')
    (huv : u ≫ coprod.desc pX pY = v ≫ b)

/-- The lift into `X' ⨿ Y'`, built piecewise over the decomposition of `T` along `u`. -/
noncomputable def coprodPbLift : T ⟶ X' ⨿ Y' :=
  (BinaryCofan.IsColimit.desc' (coprodPullbackIsColimit u)
    (hX.lift (pullback.snd u coprod.inl) (pullback.fst _ _ ≫ v) (by
      rw [Category.assoc, ← huv, ← Category.assoc, pullback.condition, Category.assoc,
        coprod.inl_desc]) ≫ coprod.inl)
    (hY.lift (pullback.snd u coprod.inr) (pullback.fst _ _ ≫ v) (by
      rw [Category.assoc, ← huv, ← Category.assoc, pullback.condition, Category.assoc,
        coprod.inr_desc]) ≫ coprod.inr)).1

lemma coprodPbLift_inl : pullback.fst u coprod.inl ≫ coprodPbLift hX hY u v huv =
    hX.lift (pullback.snd u coprod.inl) (pullback.fst _ _ ≫ v) (by
      rw [Category.assoc, ← huv, ← Category.assoc, pullback.condition, Category.assoc,
        coprod.inl_desc]) ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (coprodPullbackIsColimit u) _ _).2.1

lemma coprodPbLift_inr : pullback.fst u coprod.inr ≫ coprodPbLift hX hY u v huv =
    hY.lift (pullback.snd u coprod.inr) (pullback.fst _ _ ≫ v) (by
      rw [Category.assoc, ← huv, ← Category.assoc, pullback.condition, Category.assoc,
        coprod.inr_desc]) ≫ coprod.inr :=
  (BinaryCofan.IsColimit.desc' (coprodPullbackIsColimit u) _ _).2.2

lemma coprodPb_ext {W : C} {f g : T ⟶ W} (h₁ : pullback.fst u coprod.inl ≫ f = pullback.fst u coprod.inl ≫ g)
    (h₂ : pullback.fst u coprod.inr ≫ f = pullback.fst u coprod.inr ≫ g) : f = g :=
  BinaryCofan.IsColimit.hom_ext (coprodPullbackIsColimit u) h₁ h₂

lemma coprodPbLift_fst : coprodPbLift hX hY u v huv ≫ coprod.map gX gY = u := by
  apply coprodPb_ext u
  · rw [reassoc_of% (coprodPbLift_inl hX hY u v huv), coprod.inl_map, IsPullback.lift_fst_assoc,
      pullback.condition]
  · rw [reassoc_of% (coprodPbLift_inr hX hY u v huv), coprod.inr_map, IsPullback.lift_fst_assoc,
      pullback.condition]

lemma coprodPbLift_snd : coprodPbLift hX hY u v huv ≫ coprod.desc pX' pY' = v := by
  apply coprodPb_ext u
  · rw [reassoc_of% (coprodPbLift_inl hX hY u v huv)]
    simp only [coprod.inl_desc, IsPullback.lift_snd]
  · rw [reassoc_of% (coprodPbLift_inr hX hY u v huv)]
    simp only [coprod.inr_desc, IsPullback.lift_snd]

lemma coprodPbLift_uniq (m : T ⟶ X' ⨿ Y') (h₁ : m ≫ coprod.map gX gY = u)
    (h₂ : m ≫ coprod.desc pX' pY' = v) : m = coprodPbLift hX hY u v huv := by
  apply coprodPb_ext u
  · rw [coprodPbLift_inl]
    have hk := (isPullback_inl_coprodMap gX gY).lift_fst (pullback.fst u coprod.inl ≫ m)
      (pullback.snd _ _) (by rw [Category.assoc, h₁, pullback.condition])
    rw [← hk]
    congr 1
    apply hX.hom_ext
    · rw [IsPullback.lift_fst, (isPullback_inl_coprodMap gX gY).lift_snd]
    · rw [IsPullback.lift_snd]
      have := (isPullback_inl_coprodMap gX gY).lift_fst (pullback.fst u coprod.inl ≫ m)
        (pullback.snd _ _) (by rw [Category.assoc, h₁, pullback.condition]) =≫ coprod.desc pX' pY'
      simp only [Category.assoc, coprod.inl_desc, h₂] at this
      exact this
  · rw [coprodPbLift_inr]
    have hk := (isPullback_inr_coprodMap gX gY).lift_fst (pullback.fst u coprod.inr ≫ m)
      (pullback.snd _ _) (by rw [Category.assoc, h₁, pullback.condition])
    rw [← hk]
    congr 1
    apply hY.hom_ext
    · rw [IsPullback.lift_fst, (isPullback_inr_coprodMap gX gY).lift_snd]
    · rw [IsPullback.lift_snd]
      have := (isPullback_inr_coprodMap gX gY).lift_fst (pullback.fst u coprod.inr ≫ m)
        (pullback.snd _ _) (by rw [Category.assoc, h₁, pullback.condition]) =≫ coprod.desc pX' pY'
      simp only [Category.assoc, coprod.inr_desc, h₂] at this
      exact this

include hX hY in
/-- The coproduct of two pullback squares over the same base map is a pullback square. -/
theorem isPullback_coprod :
    IsPullback (coprod.map gX gY) (coprod.desc pX' pY') (coprod.desc pX pY) b := by
  refine IsPullback.of_isLimit' ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, hX.w]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, hY.w]⟩ ?_
  exact PullbackCone.IsLimit.mk _ (fun s => coprodPbLift hX hY s.fst s.snd s.condition)
    (fun s => coprodPbLift_fst hX hY s.fst s.snd s.condition)
    (fun s => coprodPbLift_snd hX hY s.fst s.snd s.condition)
    (fun s m h₁ h₂ => coprodPbLift_uniq hX hY s.fst s.snd s.condition m h₁ h₂)

end coprodPb

section sigmaPb

variable {ι : Type} [Finite ι] {B B' : C} {X X' : ι → C} {pX : ∀ i, X i ⟶ B} {pX' : ∀ i, X' i ⟶ B'}
  {g : ∀ i, X' i ⟶ X i} {b : B' ⟶ B} (h : ∀ i, IsPullback (g i) (pX' i) (pX i) b)

/-- The inverse comparison, built piecewise over the decomposition of the pullback. -/
noncomputable def sigmaPbInv : pullback (Sigma.desc pX) b ⟶ ∐ X' :=
  sigmaDescL (Sigma.desc pX) b fun i =>
    (h i).lift (pullback.fst _ _) (pullback.snd _ _) (by
      have := pullback.condition (f := Sigma.ι X i ≫ Sigma.desc pX) (g := b)
      exact (congrArg (pullback.fst _ _ ≫ ·) (Sigma.ι_desc pX i).symm).trans this) ≫ Sigma.ι X' i

include h in
/-- A finite coproduct of pullback squares over the same base map is a pullback square. -/
theorem isPullback_sigma :
    IsPullback (Limits.Sigma.map g) (Sigma.desc pX') (Sigma.desc pX) b := by
  have w : Limits.Sigma.map g ≫ Sigma.desc pX = Sigma.desc pX' ≫ b := by
    apply Sigma.hom_ext; intro i
    rw [Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc, (h i).w]
  let can : ∐ X' ⟶ pullback (Sigma.desc pX) b := pullback.lift _ _ w
  have hι : ∀ i, Sigma.ι X' i ≫ can =
      pullback.lift (f := Sigma.ι X i ≫ Sigma.desc pX) (g := b) (g i) (pX' i)
        (by rw [Sigma.ι_desc]; exact (h i).w) ≫ sigmaPieceL (Sigma.desc pX) b i := fun i => by
    apply pullback.hom_ext
    · simp only [can, sigmaPieceL, Category.assoc, pullback.lift_fst, pbMap_fst,
        pullback.lift_fst_assoc, Sigma.ι_map]
    · simp only [can, sigmaPieceL, Category.assoc, pullback.lift_snd, pbMap_snd,
        Category.comp_id, Sigma.ι_desc]
  have e1 : can ≫ sigmaPbInv h = 𝟙 _ := by
    apply Sigma.hom_ext; intro i
    rw [reassoc_of% (hι i), sigmaPbInv, sigmaPieceL_descL, Category.comp_id, ← Category.assoc]
    convert Category.id_comp (Sigma.ι X' i)
    apply (h i).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have e2 : sigmaPbInv h ≫ can = 𝟙 _ := by
    apply sigmaL_hom_ext; intro i
    rw [sigmaPbInv, reassoc_of% (sigmaPieceL_descL (Sigma.desc pX) b _ i), Category.comp_id,
      Category.assoc, hι i, ← Category.assoc]
    convert Category.id_comp (sigmaPieceL (Sigma.desc pX) b i)
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, IsPullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, IsPullback.lift_snd, Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨w⟩ ⟨can, sigmaPbInv h, e1, e2⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

end sigmaPb

/-- A lift followed by a map of pullbacks. -/
@[reassoc] lemma lift_pullbackMap {T X Y Z X' Y' Z' : C} {f₁ : X ⟶ Z} {g₁ : Y ⟶ Z} {f₂ : X' ⟶ Z'}
    {g₂ : Y' ⟶ Z'} (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f₁ ≫ i₃ = i₁ ≫ f₂)
    (e₂ : g₁ ≫ i₃ = i₂ ≫ g₂) (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ f₁ = b ≫ g₁) :
    pullback.lift a b h ≫ pullback.map f₁ g₁ f₂ g₂ i₁ i₂ i₃ e₁ e₂ =
      pullback.lift (a ≫ i₁) (b ≫ i₂) (by rw [Category.assoc, ← e₁, ← Category.assoc, h,
        Category.assoc, e₂, Category.assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]

section fiberPb

variable {B B' X Y X' Y' : C} {pX : X ⟶ B} {pY : Y ⟶ B} {pX' : X' ⟶ B'} {pY' : Y' ⟶ B'}
  {gX : X' ⟶ X} {gY : Y' ⟶ Y} {b : B' ⟶ B}

/-- Fiber products of pullback squares over the same base map form a pullback square. -/
theorem isPullback_pullbackMap (hX : IsPullback gX pX' pX b) (hY : IsPullback gY pY' pY b) :
    IsPullback (pullback.map pX' pY' pX pY gX gY b hX.w.symm hY.w.symm)
      (pullback.fst pX' pY' ≫ pX') (pullback.fst pX pY ≫ pX) b := by
  refine IsPullback.of_isLimit' ⟨by
    rw [pbMap_fst_assoc, hX.w, Category.assoc]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => pullback.lift (hX.lift (s.fst ≫ pullback.fst _ _) s.snd
        (by rw [Category.assoc]; exact s.condition))
      (hY.lift (s.fst ≫ pullback.snd _ _) s.snd
        (by rw [Category.assoc, ← pullback.condition]; exact s.condition))
      (by rw [IsPullback.lift_snd, IsPullback.lift_snd])) ?_ ?_ ?_
  · intro s
    apply pullback.hom_ext
    · rw [Category.assoc, pbMap_fst, pullback.lift_fst_assoc, IsPullback.lift_fst]
    · rw [Category.assoc, pbMap_snd, pullback.lift_snd_assoc, IsPullback.lift_fst]
  · intro s
    rw [pullback.lift_fst_assoc, IsPullback.lift_snd]
  · intro s m h₁ h₂
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hX.hom_ext
      · rw [IsPullback.lift_fst, ← h₁, Category.assoc, Category.assoc, pbMap_fst]
      · rw [IsPullback.lift_snd, ← h₂, Category.assoc]
    · rw [pullback.lift_snd]
      apply hY.hom_ext
      · rw [IsPullback.lift_fst, ← h₁, Category.assoc, Category.assoc, pbMap_snd]
      · rw [IsPullback.lift_snd, ← h₂, Category.assoc]
        exact congrArg (m ≫ ·) pullback.condition.symm

end fiberPb

end StableAdams.AlgebraicPermutativeCategories
