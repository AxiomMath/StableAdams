module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.ForgetfulMap
public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.VertexFiber
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar over a base simplex is the actual pullback of `T_D X → N B`

For `τ : [r] → B` (`τHat τ : Δ[r] ⟶ N B`, the Yoneda map), `diag P_τ` with `pFst : diag P_τ → T_D X`
(the element strings) and `pSnd : diag P_τ → Δ[r]` (the base indices) is a pullback of `tproj X` along `τHat τ`
(`isPullback_pBar`), hence `pIso : diag P_τ ≅ pullback (tproj X) (τHat τ)` over both legs.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D) {r : ℕ} (τ : ComposableArrows B r)

/-- The Yoneda map `Δ[r] ⟶ N B` of a base simplex. -/
abbrev τHat : (Δ[r] : SSet.{u}) ⟶ nerve B := SSet.yonedaEquiv.symm τ

/-- Elements of a `P`-row as elements of `X`. -/
def elOf (m : ℕ) : PObj X τ m ⥤ El X m where
  obj a := elMk X (τ.obj a.i) a.x
  map φ := ⟨φ.f, φ.hx⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma elOf_natural {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) : resP X τ θ ⋙ elOf X τ p = elOf X τ m ⋙ elMap X θ := rfl

/-- `P_τ → bar X`. -/
def pToBar : pBar X τ ⟶ bar X where
  app m := nerveMap (elOf X τ m.unop.len)
  naturality _ _ θ := by
    change nerveMap (resP X τ θ.unop ⋙ elOf X τ _) = nerveMap (elOf X τ _ ⋙ elMap X θ.unop)
    rw [elOf_natural]

/-- **The first leg** `diag P_τ → T_D X`. -/
def pFst : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (pBar X τ) ⟶ TBar X := StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (pToBar X τ)

/-- The base indices of a `P`-string, as a simplex of `Δ[r]`. -/
def idxOf {q : ℕ} (σ : ComposableArrows (PObj X τ q) q) : ⦋q⦌ ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => (σ.obj k).i, fun _ _ h => PHom.le (σ.map (homOfLE h))⟩

/-- **The second leg** `diag P_τ → Δ[r]`. -/
def pSnd : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (pBar X τ) ⟶ Δ[r] where
  app U := TypeCat.ofHom fun σ =>
    SSet.stdSimplex.objEquiv.symm (idxOf X τ (σ : ComposableArrows (PObj X τ U.unop.len) U.unop.len))
  naturality _ _ _ := rfl

lemma τHat_app {U : SimplexCategoryᵒᵖ} (α : (Δ[r] : SSet.{u}).obj U) :
    (τHat τ).app U α = (nerve B).map (SSet.stdSimplex.objEquiv α).op τ := rfl

/-- **The square commutes.** -/
theorem pBar_w : pFst X τ ≫ tproj X = pSnd X τ ≫ τHat τ := by
  ext U σ
  refine ComposableArrows.ext (fun _ => rfl) fun k hk => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((σ : ComposableArrows (PObj X τ U.unop.len) U.unop.len).map _).hf

/-! ### Lifting element strings over `τ` -/

variable {X}

/-- Transport of the value of an element along an equality of its object. -/
def elx {q : ℕ} (e : El X q) {b : B} (h : e.1 = b) : (X.X b).obj (op ⦋q⦌) := h ▸ e.2

lemma el_eq_mk {q : ℕ} (e : El X q) {b : B} (h : e.1 = b) : e = elMk X b (elx e h) := by
  obtain ⟨x⟩ := e
  subst h
  rfl

lemma elx_heq {q : ℕ} (e : El X q) {b : B} (h : e.1 = b) : HEq (elx e h) e.2 := by
  obtain ⟨x⟩ := e
  subst h
  rfl

lemma conj_val_heq {q : ℕ} {e₁ e₂ e₁' e₂' : El X q} (h : e₁ = e₁') (h' : e₂ = e₂') (g : e₁ ⟶ e₂) :
    HEq (eqToHom h.symm ≫ g ≫ eqToHom h').1 g.1 := by
  subst h h'
  simp

lemma conj_eqToHom {C : Type*} [Category C] {a a' b b' : C} (f : a ⟶ b) (h1 : a = a') (h2 : a' = a)
    (h3 : b = b') (h4 : b' = b) : eqToHom h1 ≫ (eqToHom h2 ≫ f ≫ eqToHom h3) ≫ eqToHom h4 = f := by
  subst h1 h3
  simp

variable (X)

/-- The objects of an element string lying over `τ ∘ α`. -/
lemma str_obj_eq {q : ℕ} (e : ComposableArrows (El X q) q) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ) (k : Fin (q + 1)) :
    (e.obj k).1 = τ.obj (α.toOrderHom k) :=
  congrArg (fun F : ComposableArrows B q => F.obj k) h

/-- The tags of an element string lying over `τ ∘ α`. -/
lemma str_tag {q : ℕ} (e : ComposableArrows (El X q) q) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ) {k l : Fin (q + 1)} (φ : k ⟶ l) :
    D.tag (eqToHom (el_eq_mk (e.obj k) (str_obj_eq X τ e α h k)).symm ≫ e.map φ ≫
      eqToHom (el_eq_mk (e.obj l) (str_obj_eq X τ e α h l))).1 =
      τ.map (homOfLE (α.toOrderHom.monotone (leOfHom φ))) := by
  have e1 := Functor.congr_hom h φ
  change (elTag X q).map (eqToHom _ ≫ e.map φ ≫ eqToHom _) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change _ ≫ ((nerveMap (elTag X q)).app (op ⦋q⦌) e).map φ ≫ _ = _
  rw [e1]
  exact conj_eqToHom _ _ _ _ _

/-- **The lift of an element string over `τ ∘ α` to a `P`-string.** -/
def liftP {q : ℕ} (e : ComposableArrows (El X q) q) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ) : ComposableArrows (PObj X τ q) q where
  obj k := ⟨α.toOrderHom k, elx (e.obj k) (str_obj_eq X τ e α h k)⟩
  map {k l} φ := ⟨α.toOrderHom.monotone (leOfHom φ),
    (eqToHom (el_eq_mk (e.obj k) (str_obj_eq X τ e α h k)).symm ≫ e.map φ ≫
      eqToHom (el_eq_mk (e.obj l) (str_obj_eq X τ e α h l))).1, str_tag X τ e α h φ,
    (eqToHom (el_eq_mk (e.obj k) (str_obj_eq X τ e α h k)).symm ≫ e.map φ ≫
      eqToHom (el_eq_mk (e.obj l) (str_obj_eq X τ e α h l))).2⟩
  map_id k := PHom.ext (by
    change (eqToHom _ ≫ e.map (𝟙 k) ≫ eqToHom _).1 = (𝟙 (elMk X _ _) : elMk X _ _ ⟶ elMk X _ _).1
    rw [e.map_id]
    simp)
  map_comp {k l j} φ ψ := PHom.ext (by
    change (eqToHom _ ≫ e.map (φ ≫ ψ) ≫ eqToHom _).1 =
      ((eqToHom (el_eq_mk (e.obj k) (str_obj_eq X τ e α h k)).symm ≫ e.map φ ≫
        eqToHom (el_eq_mk (e.obj l) (str_obj_eq X τ e α h l))) ≫
        (eqToHom (el_eq_mk (e.obj l) (str_obj_eq X τ e α h l)).symm ≫ e.map ψ ≫
        eqToHom (el_eq_mk (e.obj j) (str_obj_eq X τ e α h j)))).1
    rw [e.map_comp]
    simp)

lemma idxOf_liftP {q : ℕ} (e : ComposableArrows (El X q) q) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ) : idxOf X τ (liftP X τ e α h) = α := by
  apply SimplexCategory.Hom.ext
  ext k
  rfl

lemma elOf_liftP {q : ℕ} (e : ComposableArrows (El X q) q) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ) : liftP X τ e α h ⋙ elOf X τ q = e :=
  CategoryTheory.Functor.ext (fun k => (el_eq_mk (e.obj k) (str_obj_eq X τ e α h k)).symm) fun _ _ _ => rfl

lemma liftP_self {q : ℕ} (σ : ComposableArrows (PObj X τ q) q)
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) (σ ⋙ elOf X τ q) = (nerve B).map (idxOf X τ σ).op τ) :
    liftP X τ (σ ⋙ elOf X τ q) (idxOf X τ σ) h = σ := by
  have hobj : ∀ k, (liftP X τ (σ ⋙ elOf X τ q) (idxOf X τ σ) h).obj k = σ.obj k := fun k =>
    PObj.ext_same rfl (by exact elx_heq ((σ ⋙ elOf X τ q).obj k) (str_obj_eq X τ _ _ h k))
  exact CategoryTheory.Functor.ext hobj fun k l φ => PHom.eq_eqToHom (hobj k) (hobj l) _ _
    (conj_val_heq (el_eq_mk ((σ ⋙ elOf X τ q).obj k) (str_obj_eq X τ _ _ h k))
      (el_eq_mk ((σ ⋙ elOf X τ q).obj l) (str_obj_eq X τ _ _ h l)) _)

lemma liftP_congr {q : ℕ} {e e' : ComposableArrows (El X q) q} {α α' : ⦋q⦌ ⟶ ⦋r⦌} (he : e = e') (hα : α = α')
    (h : (nerveMap (elTag X q)).app (op ⦋q⦌) e = (nerve B).map α.op τ)
    (h' : (nerveMap (elTag X q)).app (op ⦋q⦌) e' = (nerve B).map α'.op τ) : liftP X τ e α h = liftP X τ e' α' h' := by
  subst he hα
  rfl

lemma pBar_w_app {q : ℕ} (σ : ComposableArrows (PObj X τ q) q) :
    (nerveMap (elTag X q)).app (op ⦋q⦌) (σ ⋙ elOf X τ q) = (nerve B).map (idxOf X τ σ).op τ := by
  refine ComposableArrows.ext (fun _ => rfl) fun k hk => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (σ.map _).hf

/-- **`diag P_τ` is the pullback of `T_D X → N B` along `τ`.** -/
theorem isPullback_pBar : IsPullback (pFst X τ) (pSnd X τ) (tproj X) (τHat τ) := by
  refine ⟨⟨pBar_w X τ⟩, ⟨evaluationJointlyReflectsLimits _ fun ⟨⟨n⟩⟩ => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
  dsimp
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (pBar_w X τ) _, fun σ σ' ⟨h1, h2⟩ => ?_, fun e α h => ?_⟩
  · have hidx : idxOf X τ (σ : ComposableArrows (PObj X τ n) n) = idxOf X τ σ' :=
      SSet.stdSimplex.objEquiv.symm.injective h2
    have he : (σ : ComposableArrows (PObj X τ n) n) ⋙ elOf X τ n = (σ' : ComposableArrows (PObj X τ n) n) ⋙ elOf X τ n :=
      h1
    exact (liftP_self X τ σ (pBar_w_app X τ σ)).symm.trans
      ((liftP_congr X τ he hidx _ (pBar_w_app X τ σ')).trans (liftP_self X τ σ' (pBar_w_app X τ σ')))
  · refine ⟨(liftP X τ e (SSet.stdSimplex.objEquiv α) h : ComposableArrows (PObj X τ n) n), ?_, ?_⟩
    · exact elOf_liftP X τ e _ h
    · change SSet.stdSimplex.objEquiv.symm (idxOf X τ (liftP X τ e (SSet.stdSimplex.objEquiv α) h)) = α
      exact (congrArg SSet.stdSimplex.objEquiv.symm (idxOf_liftP X τ _ _ h)).trans (Equiv.symm_apply_apply _ _)

/-- **The pulled-back total bar**: `diag P_τ ≅ pullback (tproj X) (τHat τ)`. -/
noncomputable def pIso : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (pBar X τ) ≅ pullback (tproj X) (τHat τ) :=
  (isPullback_pBar X τ).isoPullback

lemma pIso_hom_fst : (pIso X τ).hom ≫ pullback.fst (tproj X) (τHat τ) = pFst X τ :=
  IsPullback.isoPullback_hom_fst _

lemma pIso_hom_snd : (pIso X τ).hom ≫ pullback.snd (tproj X) (τHat τ) = pSnd X τ :=
  IsPullback.isoPullback_hom_snd _

end StableAdams.SectionedFibrationClassification.OpRec
