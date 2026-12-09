module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.FamilyHomotopy

@[expose] public section

/-!
# Compatibility of family homotopies with composition

* `ContNatTrans.whiskerR`: a continuous transformation whiskered by a continuous internal functor;
* `levelHomotopy_whiskerR`: its level homotopy is the image of the original one;
* **`famNatHtpy_comp`**: `famNatHtpy hc ≫ B_sing Φ = famNatHtpy (hc.whiskerR Φ)`;
* **`famNatHtpy_precomp`**: `(B_sing Ψ ▷ Δ[1]) ≫ famNatHtpy hc = famNatHtpy (hc.whiskerL Ψ)`;
* **`famNatHtpy_const`**: for a constant family the homotopy is `ContNatTrans.homotopyMap`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite unitInterval
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SingCyl StableAdams.SectionedFibrationClassification.ContArrowFunctor

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

variable {C D E : ContArrowCat.{u}}

/-- A continuous transformation whiskered on the right by a continuous internal functor. -/
def ctWhiskerR {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) (Φ : ContArrowFunctor D E) :
    ContNatTrans (F.comp Φ) (G.comp Φ) where
  app c := Φ.morMap (τ.app c)
  continuous_app := Φ.continuous_morMap.comp τ.continuous_app
  src_app c := by rw [Φ.src_morMap, τ.src_app]; rfl
  tgt_app c := by rw [Φ.tgt_morMap, τ.tgt_app]; rfl
  naturality f := by
    have h := congrArg Φ.morMap (τ.naturality f)
    rw [Φ.morMap_comp, Φ.morMap_comp] at h
    exact h

/-- A continuous transformation whiskered on the left by a continuous internal functor. -/
def ctWhiskerL {F G : ContArrowFunctor D E} (τ : ContNatTrans F G) (Ψ : ContArrowFunctor C D) :
    ContNatTrans (Ψ.comp F) (Ψ.comp G) where
  app c := τ.app (Ψ.obMap c)
  continuous_app := τ.continuous_app.comp Ψ.continuous_obMap
  src_app c := τ.src_app _
  tgt_app c := τ.tgt_app _
  naturality f := by
    have h := τ.naturality (Ψ.morMap f)
    simp only [Ψ.tgt_morMap, Ψ.src_morMap] at h
    exact h

theorem mk₁_app_whiskerR {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) (Φ : ContArrowFunctor D E)
    (k₁ k₂ : Fin 2) (h : k₁ ⟶ k₂) (x : C.Obj) :
    ((((ComposableArrows.mk₁ (ctWhiskerR τ Φ).toNatTrans).map h).app x : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      Φ.morMap ((((ComposableArrows.mk₁ τ.toNatTrans).map h).app x : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have hg := leOfHom h
  fin_cases k₁ <;> fin_cases k₂
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    exact (Φ.morMap_ident _).symm
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    rfl
  · exact absurd hg (by decide)
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    exact (Φ.morMap_ident _).symm

theorem mk₁_obj_whiskerR {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) (Φ : ContArrowFunctor D E)
    (k : Fin 2) {x y : C.Obj} (f : x ⟶ y) :
    ((((ComposableArrows.mk₁ (ctWhiskerR τ Φ).toNatTrans).obj k).map f : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      Φ.morMap ((((ComposableArrows.mk₁ τ.toNatTrans).obj k).map f : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  fin_cases k <;> rfl

theorem levelHomotopy_whiskerR {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) (Φ : ContArrowFunctor D E)
    {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) (s : C.Level n) :
    (ctWhiskerR τ Φ).levelHomotopy α s = Φ.levelMap n (τ.levelHomotopy α s) := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j g => ?_
  · change ((ComposableArrows.mk₁ (ctWhiskerR τ Φ).toNatTrans).obj (α.obj i)).obj _ =
      Φ.obMap (((ComposableArrows.mk₁ τ.toNatTrans).obj (α.obj i)).obj _)
    generalize α.obj i = k
    fin_cases k <;> rfl
  · apply ArrowCat.hom_ext
    refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
    change E.comp _ _ _ = Φ.morMap (D.comp _ _ _)
    rw [Φ.morMap_comp]
    exact ArrowCat.comp_congr E.toArrowCat (mk₁_app_whiskerR τ Φ _ _ _ _) (mk₁_obj_whiskerR τ Φ _ _) _

theorem mk₁_app_whiskerL {F G : ContArrowFunctor D E} (τ : ContNatTrans F G) (Ψ : ContArrowFunctor C D)
    (k₁ k₂ : Fin 2) (h : k₁ ⟶ k₂) (x : C.Obj) :
    ((((ComposableArrows.mk₁ (ctWhiskerL τ Ψ).toNatTrans).map h).app x : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      ((((ComposableArrows.mk₁ τ.toNatTrans).map h).app (Ψ.obMap x) : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have hg := leOfHom h
  fin_cases k₁ <;> fin_cases k₂
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    rfl
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    rfl
  · exact absurd hg (by decide)
  · rw [ComposableArrows.mk₁_map, ComposableArrows.mk₁_map]
    rfl

theorem mk₁_obj_whiskerL {F G : ContArrowFunctor D E} (τ : ContNatTrans F G) (Ψ : ContArrowFunctor C D)
    (k : Fin 2) {x y : C.Obj} (f : x ⟶ y) :
    ((((ComposableArrows.mk₁ (ctWhiskerL τ Ψ).toNatTrans).obj k).map f : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      ((((ComposableArrows.mk₁ τ.toNatTrans).obj k).map (Ψ.toFunctor.map f) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val := by
  fin_cases k <;> rfl

theorem levelHomotopy_whiskerL {F G : ContArrowFunctor D E} (τ : ContNatTrans F G) (Ψ : ContArrowFunctor C D)
    {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) (s : C.Level n) :
    (ctWhiskerL τ Ψ).levelHomotopy α s = τ.levelHomotopy α (Ψ.levelMap n s) := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j g => ?_
  · change ((ComposableArrows.mk₁ (ctWhiskerL τ Ψ).toNatTrans).obj (α.obj i)).obj _ =
      ((ComposableArrows.mk₁ τ.toNatTrans).obj (α.obj i)).obj _
    generalize α.obj i = k
    fin_cases k <;> rfl
  · apply ArrowCat.hom_ext
    refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
    change E.comp _ _ _ = E.comp _ _ _
    exact ArrowCat.comp_congr E.toArrowCat (mk₁_app_whiskerL τ Ψ _ _ _ _) (mk₁_obj_whiskerL τ Ψ _ _) _

/-! ### Family homotopies under composition -/

section Fam

variable {F G : I → ContArrowFunctor C D} {τ : ∀ t, ContNatTrans (F t) (G t)}

theorem FamNatCont.whiskerR (hc : FamNatCont F G τ) (Φ : ContArrowFunctor D E) :
    FamNatCont (fun t => (F t).comp Φ) (fun t => (G t).comp Φ) (fun t => ctWhiskerR (τ t) Φ) where
  hFob := Φ.continuous_obMap.comp hc.hFob
  hFmor := Φ.continuous_morMap.comp hc.hFmor
  hGob := Φ.continuous_obMap.comp hc.hGob
  hGmor := Φ.continuous_morMap.comp hc.hGmor
  happ := Φ.continuous_morMap.comp hc.happ

theorem FamNatCont.whiskerL {B : ContArrowCat.{u}} (hc : FamNatCont F G τ) (Ψ : ContArrowFunctor B C) :
    FamNatCont (fun t => Ψ.comp (F t)) (fun t => Ψ.comp (G t)) (fun t => ctWhiskerL (τ t) Ψ) where
  hFob := hc.hFob.comp (continuous_fst.prodMk (Ψ.continuous_obMap.comp continuous_snd))
  hFmor := hc.hFmor.comp (continuous_fst.prodMk (Ψ.continuous_morMap.comp continuous_snd))
  hGob := hc.hGob.comp (continuous_fst.prodMk (Ψ.continuous_obMap.comp continuous_snd))
  hGmor := hc.hGmor.comp (continuous_fst.prodMk (Ψ.continuous_morMap.comp continuous_snd))
  happ := hc.happ.comp (continuous_fst.prodMk (Ψ.continuous_obMap.comp continuous_snd))

/-- **Postcomposition.** -/
theorem famNatHtpy_comp (hc : FamNatCont F G τ) (Φ : ContArrowFunctor D E) :
    famNatHtpy hc ≫ Φ.singNerveMap = famNatHtpy (hc.whiskerR Φ) := by
  ext U ⟨w, a⟩
  apply (TopCat.toSSetObjEquivSet (E.internalNerve.obj U) U).injective
  ext s
  change (Φ.nerveMap.app U).hom (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal hc w a) s) =
    TopCat.toSSetObjEquivSet (E.internalNerve.obj U) U (famNatVal (hc.whiskerR Φ) w a) s
  rw [famNatVal_apply, famNatVal_apply]
  exact (levelHomotopy_whiskerR _ Φ _ _).symm

/-- **Precomposition.** -/
theorem famNatHtpy_precomp {B : ContArrowCat.{u}} (hc : FamNatCont F G τ) (Ψ : ContArrowFunctor B C) :
    (Ψ.singNerveMap ▷ Δ[1]) ≫ famNatHtpy hc = famNatHtpy (hc.whiskerL Ψ) := by
  ext U ⟨w, a⟩
  apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U).injective
  ext s
  change TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal hc (Ψ.singNerveMap.app U w) a) s =
    TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal (hc.whiskerL Ψ) w a) s
  rw [famNatVal_apply, famNatVal_apply]
  exact (levelHomotopy_whiskerL _ Ψ _ _).symm

end Fam

theorem FamNatCont.const {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) :
    FamNatCont (fun _ => F) (fun _ => G) (fun _ => τ) where
  hFob := F.continuous_obMap.comp continuous_snd
  hFmor := F.continuous_morMap.comp continuous_snd
  hGob := G.continuous_obMap.comp continuous_snd
  hGmor := G.continuous_morMap.comp continuous_snd
  happ := τ.continuous_app.comp continuous_snd

/-- **A constant family gives the homotopy of the transformation.** -/
theorem famNatHtpy_const {F G : ContArrowFunctor C D} (τ : ContNatTrans F G) :
    famNatHtpy (FamNatCont.const τ) = τ.homotopyMap := by
  ext U ⟨w, a⟩
  apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U).injective
  ext s
  change TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal (FamNatCont.const τ) w a) s = _
  rw [famNatVal_apply]
  rfl

/-- The family homotopy as a simplicial homotopy. -/
def famNatHomotopy {F G : I → ContArrowFunctor C D} {τ : ∀ t, ContNatTrans (F t) (G t)} (hc : FamNatCont F G τ) :
    SSet.Homotopy (F 0).singNerveMap (G 1).singNerveMap where
  h := famNatHtpy hc
  h₀ := famNatHtpy_ι₀ hc
  h₁ := famNatHtpy_ι₁ hc
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end StableAdams.SectionedFibrationClassification.FracQ
