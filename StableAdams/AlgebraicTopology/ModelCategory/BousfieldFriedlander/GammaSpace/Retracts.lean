module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of `λ_n`, `μ_n` on squares; retract closure of the BF classes

Record `bf-strict-reduced-gamma-model` (proof, second paragraph): the relative latching and
matching assignments are functors on the arrow category, so they carry retract diagrams to retract
diagrams; the pointed group cofibrations (mono + free off the image) and the Kan fibrations are
retract-closed. Hence `BFCof`, `BFFib` (and `BFWeak`, objectwise) are stable under retracts.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PointedSimplicialSetModel.PointedModel

attribute [local instance] KanQuillen.modelCategory

variable (n : ℕ)

lemma latchFunctor_comp {A B C : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    latchFunctor n A (f ≫ g) = latchFunctor n A f ≫ latchFunctor n B g := by
  apply Action.Hom.ext
  simp only [latchFunctor, actMap_hom, Functor.map_comp, NatTrans.comp_app, Action.comp_hom]

lemma latchFunctor_id (A : FinPt ⥤ PtSSet.{u}) : latchFunctor n A (𝟙 A) = 𝟙 _ := by
  apply Action.Hom.ext
  simp only [latchFunctor, actMap_hom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Action.id_hom]

lemma matchFunctor_comp {A B C : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    matchFunctor n A (f ≫ g) = matchFunctor n A f ≫ matchFunctor n B g := by
  apply Action.Hom.ext
  simp only [matchFunctor, actMap_hom, Functor.map_comp, NatTrans.comp_app, Action.comp_hom]

lemma matchFunctor_id (A : FinPt ⥤ PtSSet.{u}) : matchFunctor n A (𝟙 A) = 𝟙 _ := by
  apply Action.Hom.ext
  simp only [matchFunctor, actMap_hom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Action.id_hom]

section Sq

variable {A B A' B' : FinPt ⥤ PtSSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}

/-- The map of sources of `λ_n` induced by a square `(a, b) : f ⟶ g`. -/
noncomputable def latchSrcMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    relLatchSrc n f ⟶ relLatchSrc n g :=
  pushout.map _ _ _ _ (a.app (FinPt.of n)) (latchFunctor n B b).hom (latchFunctor n A a).hom
    (congrArg Action.Hom.hom (latchMap_naturality n a)).symm
    (by rw [← Action.comp_hom, ← Action.comp_hom, ← latchFunctor_comp, ← latchFunctor_comp, w])

@[reassoc (attr := simp)]
lemma inl_latchSrcMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    pushout.inl _ _ ≫ latchSrcMap n a b w = a.app (FinPt.of n) ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_latchSrcMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    pushout.inr _ _ ≫ latchSrcMap n a b w = (latchFunctor n B b).hom ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma latchSrcMap_relLatch (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    latchSrcMap n a b w ≫ relLatch n g = relLatch n f ≫ b.app (FinPt.of n) := by
  apply pushout.hom_ext
  · simp only [inl_latchSrcMap_assoc, inl_relLatch, inl_relLatch_assoc]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, w]
  · simp only [inr_latchSrcMap_assoc, inr_relLatch, inr_relLatch_assoc]
    exact (congrArg Action.Hom.hom (latchMap_naturality n b))

/-- The map of targets of `μ_n` induced by a square `(a, b) : f ⟶ g`. -/
noncomputable def matchTgtMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    relMatchTgt n f ⟶ relMatchTgt n g :=
  pullback.map _ _ _ _ (b.app (FinPt.of n)) (matchFunctor n A a).hom (matchFunctor n B b).hom
    (congrArg Action.Hom.hom (matchMap_naturality n b)).symm
    (by rw [← Action.comp_hom, ← Action.comp_hom, ← matchFunctor_comp, ← matchFunctor_comp, w])

@[reassoc (attr := simp)]
lemma matchTgtMap_fst (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    matchTgtMap n a b w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b.app (FinPt.of n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma matchTgtMap_snd (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    matchTgtMap n a b w ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (matchFunctor n A a).hom :=
  pullback.lift_snd _ _ _

lemma relMatch_matchTgtMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g) :
    relMatch n f ≫ matchTgtMap n a b w = a.app (FinPt.of n) ≫ relMatch n g := by
  apply pullback.hom_ext
  · simp only [Category.assoc, matchTgtMap_fst, relMatch_fst_assoc, relMatch_fst]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, w]
  · simp only [Category.assoc, matchTgtMap_snd, relMatch_snd_assoc, relMatch_snd]
    exact (congrArg Action.Hom.hom (matchMap_naturality n a)).symm

end Sq

section Comp

variable {A B A' B' A'' B'' : FinPt ⥤ PtSSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'} {h : A'' ⟶ B''}

lemma latchSrcMap_comp (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g)
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (w' : g ≫ b' = a' ≫ h) (w'' : f ≫ (b ≫ b') = (a ≫ a') ≫ h) :
    latchSrcMap n a b w ≫ latchSrcMap n a' b' w' = latchSrcMap n (a ≫ a') (b ≫ b') w'' := by
  apply pushout.hom_ext
  · simp only [inl_latchSrcMap_assoc, inl_latchSrcMap, NatTrans.comp_app, Category.assoc]
  · simp only [inr_latchSrcMap_assoc, inr_latchSrcMap, latchFunctor_comp, Action.comp_hom,
      Category.assoc]

lemma latchSrcMap_id (w : f ≫ 𝟙 B = 𝟙 A ≫ f) : latchSrcMap n (𝟙 A) (𝟙 B) w = 𝟙 _ := by
  apply pushout.hom_ext
  · simp only [inl_latchSrcMap, NatTrans.id_app, Category.id_comp, Category.comp_id]
  · simp only [inr_latchSrcMap, latchFunctor_id, Action.id_hom, Category.id_comp,
      Category.comp_id]

lemma matchTgtMap_comp (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ g)
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (w' : g ≫ b' = a' ≫ h) (w'' : f ≫ (b ≫ b') = (a ≫ a') ≫ h) :
    matchTgtMap n a b w ≫ matchTgtMap n a' b' w' = matchTgtMap n (a ≫ a') (b ≫ b') w'' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, matchTgtMap_fst, matchTgtMap_fst_assoc, NatTrans.comp_app]
  · simp only [Category.assoc, matchTgtMap_snd, matchTgtMap_snd_assoc, matchFunctor_comp,
      Action.comp_hom]

lemma matchTgtMap_id (w : f ≫ 𝟙 B = 𝟙 A ≫ f) : matchTgtMap n (𝟙 A) (𝟙 B) w = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [matchTgtMap_fst, NatTrans.id_app, Category.id_comp, Category.comp_id]
  · simp only [matchTgtMap_snd, matchFunctor_id, Action.id_hom, Category.id_comp,
      Category.comp_id]

end Comp

section Retract

variable {X Y Z W : GammaSpace.{u}} {f : X ⟶ Y} {g : Z ⟶ W} (R : RetractArrow f g)

lemma retract_w_i : f.hom ≫ R.i.right.hom = R.i.left.hom ≫ g.hom :=
  congrArg (fun φ => φ.hom) R.i.w.symm

lemma retract_w_r : g.hom ≫ R.r.right.hom = R.r.left.hom ≫ f.hom :=
  congrArg (fun φ => φ.hom) R.r.w.symm

lemma retract_left : R.i.left.hom ≫ R.r.left.hom = 𝟙 _ :=
  congrArg (fun φ => φ.left.hom) R.retract

lemma retract_right : R.i.right.hom ≫ R.r.right.hom = 𝟙 _ :=
  congrArg (fun φ => φ.right.hom) R.retract

/-- `λ_n(f)` is a retract of `λ_n(g)`. -/
noncomputable def lamRetract : RetractArrow (relLatch n f.hom) (relLatch n g.hom) where
  i := Arrow.homMk (latchSrcMap n _ _ (retract_w_i R)) (R.i.right.hom.app (FinPt.of n))
    (latchSrcMap_relLatch n _ _ _)
  r := Arrow.homMk (latchSrcMap n _ _ (retract_w_r R)) (R.r.right.hom.app (FinPt.of n))
    (latchSrcMap_relLatch n _ _ _)
  retract := by
    apply CategoryTheory.Arrow.hom_ext
    · change latchSrcMap n _ _ (retract_w_i R) ≫ latchSrcMap n _ _ (retract_w_r R) = 𝟙 _
      rw [latchSrcMap_comp n _ _ (retract_w_i R) _ _ (retract_w_r R)
        (by rw [retract_left R, retract_right R]; rfl)]
      simp only [retract_left R, retract_right R]
      exact latchSrcMap_id n _
    · change R.i.right.hom.app _ ≫ R.r.right.hom.app _ = 𝟙 _
      rw [← NatTrans.comp_app, retract_right R]; rfl

/-- `μ_n(f)` is a retract of `μ_n(g)`. -/
noncomputable def muRetract : RetractArrow (relMatch n f.hom) (relMatch n g.hom) where
  i := Arrow.homMk (R.i.left.hom.app (FinPt.of n)) (matchTgtMap n _ _ (retract_w_i R))
    (relMatch_matchTgtMap n _ _ _).symm
  r := Arrow.homMk (R.r.left.hom.app (FinPt.of n)) (matchTgtMap n _ _ (retract_w_r R))
    (relMatch_matchTgtMap n _ _ _).symm
  retract := by
    apply CategoryTheory.Arrow.hom_ext
    · change R.i.left.hom.app _ ≫ R.r.left.hom.app _ = 𝟙 _
      rw [← NatTrans.comp_app, retract_left R]; rfl
    · change matchTgtMap n _ _ (retract_w_i R) ≫ matchTgtMap n _ _ (retract_w_r R) = 𝟙 _
      rw [matchTgtMap_comp n _ _ (retract_w_i R) _ _ (retract_w_r R)
        (by rw [retract_left R, retract_right R]; rfl)]
      simp only [retract_left R, retract_right R]
      exact matchTgtMap_id n _

end Retract

/-- Pointed group cofibrations are closed under retracts of arrows whose target maps are
equivariant. -/
lemma isPtGCof_of_retract {G : Type} [Group G] {X X' : PtSSet.{u}} {Y Y' : Action PtSSet.{u} G}
    {i : X ⟶ Y.V} {i' : X' ⟶ Y'.V} (R : RetractArrow i i')
    (hRi : ∀ g : G, (Y.ρ g).asHom ≫ R.i.right = R.i.right ≫ (Y'.ρ g).asHom)
    (h : IsPtGCof Y' i') : IsPtGCof Y i := by
  obtain ⟨hm, hfree⟩ := h
  refine ⟨(MorphismProperty.monomorphisms _).of_retract R hm, fun K y hy g hg => ?_⟩
  have rr : ∀ y : Y.V.obj K, (R.r.right.app K).toFun ((R.i.right.app K).toFun y) = y := by
    intro y
    have := congrArg (fun φ : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk i => (φ.right.app K).toFun y) R.retract
    exact this
  have hy' : (R.i.right.app K).toFun y ∉ Set.range (i'.app K).toFun := by
    rintro ⟨z, hz⟩
    apply hy
    refine ⟨(R.r.left.app K).toFun z, ?_⟩
    have hw : (i.app K).toFun ((R.r.left.app K).toFun z) =
        (R.r.right.app K).toFun ((i'.app K).toFun z) :=
      congrArg (fun φ => (φ.app K).toFun z) R.r.w
    change (i.app K).toFun ((R.r.left.app K).toFun z) = y
    rw [hw, hz, rr]
  refine hfree K _ hy' g ?_
  have hc := congrArg (fun φ => (φ.app K).toFun y) (hRi g)
  simp only [NatTrans.comp_app] at hc
  change ((Y'.ρ g).asHom.app K).toFun ((R.i.right.app K).toFun y) = (R.i.right.app K).toFun y
  have : ((Y'.ρ g).asHom.app K).toFun ((R.i.right.app K).toFun y) =
      (R.i.right.app K).toFun (((Y.ρ g).asHom.app K).toFun y) := hc.symm
  rw [this, hg]

/-- **`BFCof` is stable under retracts.** -/
instance bfCof_isStableUnderRetracts : (BFCof.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W f g} R hg n hn :=
    isPtGCof_of_retract (Y := actOf Y.obj n) (Y' := actOf W.obj n) (lamRetract n R)
      (fun σ => R.i.right.hom.naturality σ.asIso.hom)
      (hg n hn)

lemma fibP_isStableUnderRetracts : (fibP.{u}).IsStableUnderRetracts :=
  inverseImage_isStableUnderRetracts _ _

lemma weP_isStableUnderRetracts : (weP.{u}).IsStableUnderRetracts :=
  inverseImage_isStableUnderRetracts _ _

/-- **`BFFib` is stable under retracts.** -/
instance bfFib_isStableUnderRetracts : (BFFib.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W f g} R hg n := by
    have := fibP_isStableUnderRetracts.{u}
    exact MorphismProperty.of_retract (muRetract n R) (hg n)

/-- **`BFWeak` is stable under retracts.** -/
instance bfWeak_isStableUnderRetracts : (BFWeak.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W f g} R hg S := by
    have := weP_isStableUnderRetracts.{u}
    refine MorphismProperty.of_retract (P := weP.{u}) (g := g.hom.app S) ?_ (hg S)
    exact
      { i := Arrow.homMk (R.i.left.hom.app S) (R.i.right.hom.app S)
          (congrArg (fun φ => NatTrans.app φ S) (retract_w_i R)).symm
        r := Arrow.homMk (R.r.left.hom.app S) (R.r.right.hom.app S)
          (congrArg (fun φ => NatTrans.app φ S) (retract_w_r R)).symm
        retract := by
          apply CategoryTheory.Arrow.hom_ext
          · change R.i.left.hom.app S ≫ R.r.left.hom.app S = 𝟙 _
            rw [← NatTrans.comp_app, retract_left R]; rfl
          · change R.i.right.hom.app S ≫ R.r.right.hom.app S = 𝟙 _
            rw [← NatTrans.comp_app, retract_right R]; rfl }

/-- **`BFWeak` has two-out-of-three.** -/
instance bfWeak_twoOutOfThree : (BFWeak.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg S := weP_twoOutOfThree.comp_mem _ _ (hf S) (hg S)
  of_postcomp f g hg hfg S := weP_twoOutOfThree.of_postcomp _ _ (hg S) (hfg S)
  of_precomp f g hf hfg S := weP_twoOutOfThree.of_precomp _ _ (hf S) (hfg S)

end StableAdams.SectionedFibrationClassification.BFGamma
