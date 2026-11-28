module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cylinder
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial homotopies from continuous families of continuous natural transformations

For continuous families `F t, G t : C → D` (`t ∈ [0,1]`) of continuous internal functors and a family
`τ t : F t ⇒ G t` of continuous transformations, all jointly continuous in `t`:

* **`famNatHtpy`**: `B_sing C ⊗ Δ[1] → B_sing D`, `(σ, a) ↦ [s ↦ (τ λ_a(s)).levelHomotopy a (σ s)]`;
* **`famNatHtpy_ι₀`**: it starts at `B_sing (F 0)`; **`famNatHtpy_ι₁`**: it ends at `B_sing (G 1)`.

So a homotopy can move the objects (along `t`) and reset the labels (along `τ`) in one step.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite unitInterval
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SingCyl StableAdams.SectionedFibrationClassification.ContArrowFunctor

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

variable {C D : ContArrowCat.{u}} (F G : I → ContArrowFunctor C D) (τ : ∀ t, ContNatTrans (F t) (G t))

/-- Joint continuity of a family of transformations. -/
structure FamNatCont : Prop where
  hFob : Continuous fun p : I × C.Ob => (F p.1).obMap p.2
  hFmor : Continuous fun p : I × C.Mor => (F p.1).morMap p.2
  hGob : Continuous fun p : I × C.Ob => (G p.1).obMap p.2
  hGmor : Continuous fun p : I × C.Mor => (G p.1).morMap p.2
  happ : Continuous fun p : I × C.Ob => (τ p.1).app p.2

variable {F G τ} (hc : FamNatCont F G τ)

section Cont

variable {T : Type u} [TopologicalSpace T] {r : T → I} (hr : Continuous r) {n : ℕ} {w : T → C.Level n}
  (hw : Continuous w)

include hc hr hw

lemma famNat_obj (i : Fin (n + 1)) (j : Fin 2) :
    Continuous fun t : T =>
      (((ComposableArrows.mk₁ (τ (r t)).toNatTrans).obj j).obj (((w t) : ComposableArrows C.Obj n).obj i) :
        D.Ob) := by
  have hi : Continuous fun t => ((w t : ComposableArrows C.Obj n).obj i : C.Ob) :=
    (ContArrowCat.continuous_obj i).comp hw
  fin_cases j
  · exact hc.hFob.comp (hr.prodMk hi)
  · exact hc.hGob.comp (hr.prodMk hi)

lemma famNat_map_app (i : Fin (n + 1)) {j₁ j₂ : Fin 2} (g : j₁ ⟶ j₂) :
    Continuous fun t : T =>
      ((((ComposableArrows.mk₁ (τ (r t)).toNatTrans).map g).app ((w t : ComposableArrows C.Obj n).obj i) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have hi : Continuous fun t => ((w t : ComposableArrows C.Obj n).obj i : C.Ob) :=
    (ContArrowCat.continuous_obj i).comp hw
  have hg := leOfHom g
  fin_cases j₁ <;> fin_cases j₂
  · exact D.continuous_ident.comp (hc.hFob.comp (hr.prodMk hi))
  · exact hc.happ.comp (hr.prodMk hi)
  · exact absurd hg (by decide)
  · exact D.continuous_ident.comp (hc.hGob.comp (hr.prodMk hi))

lemma famNat_obj_map (j : Fin 2) {i i' : Fin (n + 1)} (h : i ≤ i') :
    Continuous fun t : T =>
      ((((ComposableArrows.mk₁ (τ (r t)).toNatTrans).obj j).map
        ((w t : ComposableArrows C.Obj n).map (homOfLE h)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have := (ContArrowCat.continuous_arr (A := C) ((i' : ℕ) - i) i i' h (by omega)).comp hw
  fin_cases j
  · exact hc.hFmor.comp (hr.prodMk this)
  · exact hc.hGmor.comp (hr.prodMk this)

end Cont

include hc in
theorem continuous_famNatLevel {n : ℕ} (α : Fin (n + 1) ⥤ Fin 2) {T : Type} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (r : T → I) (hr : Continuous r) (w : T → C.Level n) (hw : Continuous w) :
    Continuous fun t => (τ (r t)).levelHomotopy α (w t) := by
  have hcg : UCompactlyGeneratedSpace.{u} (ULift.{u} T) := inferInstance
  have hw' : Continuous fun t : ULift.{u} T => w t.down := hw.comp continuous_uliftDown
  have hr' : Continuous fun t : ULift.{u} T => r t.down := hr.comp continuous_uliftDown
  have hd : Continuous fun t : ULift.{u} T => (τ (r t.down)).levelHomotopy α (w t.down) := by
    rw [ContArrowCat.continuous_toLevel_iff]
    refine (continuous_pi fun i => famNat_obj hc hr' hw' i (α.obj i)).prodMk (continuous_pi fun i => ?_)
    exact ContArrowCat.continuous_comp_fam (famNat_map_app hc hr' hw' _ _) (famNat_obj_map hc hr' hw' _ _) _
  exact hd.comp (continuous_uliftUp (X := T))

include hc in
/-- The value of the family-transformation homotopy on `(σ, a)`. -/
def famNatVal {U : SimplexCategoryᵒᵖ} (w : C.singNerve.obj U) (a : (Δ[1] : SSet.{u}).obj U) : D.singNerve.obj U :=
  (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U).symm
    ⟨fun s => (τ (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s)).levelHomotopy
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv a)).toFunctor
      (TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U w s),
     by exact continuous_famNatLevel hc _ _ (continuous_wtI _) _ (ContinuousMap.continuous _)⟩

theorem famNatVal_apply {U : SimplexCategoryᵒᵖ} (w : C.singNerve.obj U) (a : (Δ[1] : SSet.{u}).obj U)
    (s : stdSimplex ℝ (Fin (U.unop.len + 1))) :
    TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal hc w a) s =
      (τ (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s)).levelHomotopy
        (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv a)).toFunctor
        (TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U w s) := by
  unfold famNatVal
  rw [Equiv.apply_symm_apply]
  rfl

include hc in
/-- **The family-transformation homotopy.** -/
def famNatHtpy : C.singNerve ⊗ Δ[1] ⟶ D.singNerve where
  app U := ↾fun p => famNatVal hc p.1 p.2
  naturality U V θ := by
    ext ⟨w, a⟩
    apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj V) V).injective
    ext s
    change TopCat.toSSetObjEquivSet (D.internalNerve.obj V) V
        (famNatVal hc (C.singNerve.map θ w) ((Δ[1] : SSet.{u}).map θ a)) s =
      TopCat.toSSetObjEquivSet (D.internalNerve.obj V) V (D.singNerve.map θ (famNatVal hc w a)) s
    rw [famNatVal_apply]
    change _ = D.levelMap θ.unop (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (famNatVal hc w a)
      (stdSimplex.map θ.unop.toOrderHom s))
    rw [famNatVal_apply]
    have hw : wtI (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ a)).toOrderHom s =
        wtI (SSet.stdSimplex.objEquiv a).toOrderHom (stdSimplex.map θ.unop.toOrderHom s) :=
      Subtype.ext (wt_map (n := U.unop.len) θ.unop.toOrderHom (SSet.stdSimplex.objEquiv a).toOrderHom s).symm
    rw [hw]
    have key := ConcreteCategory.congr_hom ((τ (wtI (SSet.stdSimplex.objEquiv a).toOrderHom
      (stdSimplex.map θ.unop.toOrderHom s))).levelHom_natural θ (SSet.stdSimplex.objEquiv a))
      (TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U w (stdSimplex.map θ.unop.toOrderHom s))
    have hs : TopCat.toSSetObjEquivSet (C.internalNerve.obj V) V (C.singNerve.map θ w) s =
        C.internalNerve.map θ (TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U w
          (stdSimplex.map θ.unop.toOrderHom s)) := by
      change TopCat.toSSetObjEquivSet _ V ((TopCat.toSSet.map (C.internalNerve.map θ)).app V
        ((TopCat.toSSet.obj (C.internalNerve.obj U)).map θ w)) s = _
      rw [TopCat.toSSetObjEquivSet_toSSet_map, ContinuousMap.comp_apply]
      exact congrArg _ (TopCat.toSSetObjEquivSet_naturality_apply (X := C.internalNerve.obj U) θ.unop w s)
    rw [hs]
    exact key

theorem famNatHtpy_ι₀ : SSet.ι₀ ≫ famNatHtpy hc = (F 0).singNerveMap := by
  ext ⟨⟨m⟩⟩ w
  apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)).injective
  ext s
  change TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)
      (famNatVal hc (SSet.ι₀.app (op ⦋m⦌) w).1 (SSet.ι₀.app (op ⦋m⦌) w).2) s =
    TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)
      ((TopCat.toSSet.map ((F 0).nerveMap.app (op ⦋m⦌))).app (op ⦋m⦌) w) s
  rw [famNatVal_apply]
  have h0 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ w).2).toOrderHom s = 0 :=
    Subtype.ext ((congrArg (fun g => wt g s) (funext (SSet.ι₀_app_snd_apply w))).trans (wt_const_zero s))
  rw [h0]
  have he := ContNatTrans.toCat_map_eq_const (SSet.stdSimplex.objEquiv (SSet.ι₀.app (op ⦋m⦌) w).2) 0
    (SSet.ι₀_app_snd_apply w)
  exact (congrArg (fun α => (τ 0).levelHomotopy α
    (TopCat.toSSetObjEquivSet (C.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌) (SSet.ι₀.app (op ⦋m⦌) w).1 s)) he).trans
    ((τ 0).levelHomotopy_const_zero _)

theorem famNatHtpy_ι₁ : SSet.ι₁ ≫ famNatHtpy hc = (G 1).singNerveMap := by
  ext ⟨⟨m⟩⟩ w
  apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)).injective
  ext s
  change TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)
      (famNatVal hc (SSet.ι₁.app (op ⦋m⦌) w).1 (SSet.ι₁.app (op ⦋m⦌) w).2) s =
    TopCat.toSSetObjEquivSet (D.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌)
      ((TopCat.toSSet.map ((G 1).nerveMap.app (op ⦋m⦌))).app (op ⦋m⦌) w) s
  rw [famNatVal_apply]
  have h1 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ w).2).toOrderHom s = 1 :=
    Subtype.ext ((congrArg (fun g => wt g s) (funext (SSet.ι₁_app_snd_apply w))).trans (wt_const_one s))
  rw [h1]
  have he := ContNatTrans.toCat_map_eq_const (SSet.stdSimplex.objEquiv (SSet.ι₁.app (op ⦋m⦌) w).2) 1
    (SSet.ι₁_app_snd_apply w)
  exact (congrArg (fun α => (τ 1).levelHomotopy α
    (TopCat.toSSetObjEquivSet (C.internalNerve.obj (op ⦋m⦌)) (op ⦋m⦌) (SSet.ι₁.app (op ⦋m⦌) w).1 s)) he).trans
    ((τ 1).levelHomotopy_const_one _)

end StableAdams.SectionedFibrationClassification.FracQ
