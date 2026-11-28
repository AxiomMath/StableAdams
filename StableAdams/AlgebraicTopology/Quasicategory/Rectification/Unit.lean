module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.SimplexChainPair
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit of the comma rectification adjunction

For `p : E → N B` and an `n`-simplex `e`, the unit `η(e)` is the relative-nerve simplex over `p(e)` whose
`J`-label sends `α : [m] → J` to `(e α, p(e)(α(m) → max J)) ∈ L_B E (p(e)(max J))`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve

variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (p : E ⟶ nerve B)

lemma face_mem {n : ℕ} {J : Finset (Fin (n + 1))} {V : SimplexCategoryᵒᵖ} (α : (stdSimplex.face.{u} J : SSet.{u}).obj V)
    (t : Fin (V.unop.len + 1)) : (stdSimplex.objEquiv α.1).toOrderHom t ∈ J :=
  α.2 (Finset.mem_image_of_mem _ (Finset.mem_univ t))

/-- The chain `(e α, p(e)(α(m) → max J))` in `B / p(e)(max J)`. -/
noncomputable def labChain {n : ℕ} (e : E _⦋n⦌) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) {V : SimplexCategoryᵒᵖ}
    (α : (stdSimplex.face.{u} J : SSet.{u}).obj V) :
    ComposableArrows (Over ((p.app _ e).obj (J.max' hJ))) V.unop.len :=
  overChain ((nerve B).map (stdSimplex.objEquiv α.1).op (p.app _ e))
    ((p.app _ e).map (homOfLE (Finset.le_max' J _ (face_mem α (Fin.last _)))))

lemma labChain_forget {n : ℕ} (e : E _⦋n⦌) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) {V : SimplexCategoryᵒᵖ}
    (α : (stdSimplex.face.{u} J : SSet.{u}).obj V) :
    labChain p e J hJ α ⋙ Over.forget _ = p.app _ (E.map (stdSimplex.objEquiv α.1).op e) :=
  (NatTrans.naturality_apply p _ e).symm

/-- **The `J`-label of the unit.** -/
noncomputable def lab {n : ℕ} (e : E _⦋n⦌) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) :
    (stdSimplex.face.{u} J : SSet.{u}) ⟶ LB p ((p.app _ e).obj (J.max' hJ)) where
  app V := ↾fun α => pair2 p (E.map (stdSimplex.objEquiv α.1).op e) (labChain p e J hJ α) (labChain_forget p e J hJ α)
  naturality V W θ := ConcreteCategory.hom_ext _ _ fun α => by
    obtain ⟨⟨w⟩⟩ := W
    obtain ⟨⟨v⟩⟩ := V
    change pair2 p _ (labChain p e J hJ ((stdSimplex.face J : SSet.{u}).map θ α))
        (labChain_forget p e J hJ ((stdSimplex.face J : SSet.{u}).map θ α)) =
      (LB p _).map θ.unop.op (pair2 p _ (labChain p e J hJ α) (labChain_forget p e J hJ α))
    rw [map_pair2]
    refine pair2_ext p ?_ ?_ _ _
    · rw [← Functor.map_comp_apply]
      rfl
    · rw [labChain, labChain]
      refine Eq.trans ?_ (overChain_restr (m := w) (n := v) θ.unop _ _).symm
      congr 1
      refine Eq.trans ?_ ((p.app _ e).map_comp _ _)
      exact congrArg (p.app _ e).map (Subsingleton.elim _ _)

lemma lab_app {n : ℕ} (e : E _⦋n⦌) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) {V : SimplexCategoryᵒᵖ}
    (α : (stdSimplex.face.{u} J : SSet.{u}).obj V) :
    (lab p e J hJ).app V α = pair2 p (E.map (stdSimplex.objEquiv α.1).op e) (labChain p e J hJ α)
      (labChain_forget p e J hJ α) := rfl

/-- **The labels are compatible.** -/
lemma lab_compat {n : ℕ} (e : E _⦋n⦌) (I J : Finset (Fin (n + 1))) (hI : I.Nonempty) (hJ : J.Nonempty) (h : I ⊆ J) :
    RelNerve.incl h ≫ lab p e J hJ = lab p e I hI ≫ (LBFunctor p).map ((p.app _ e).map (homOfLE (Finset.max'_subset hI h))) := by
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun α => ?_)
  change (lab p e J hJ).app V ((RelNerve.incl h).app V α) = (LBmap p _).app V ((lab p e I hI).app V α)
  rw [lab_app, lab_app, LBmap_pair2]
  refine pair2_ext p rfl ?_ _ _
  rw [labChain, labChain]
  refine Eq.trans ?_ (overChain_map _ _ _).symm
  congr 1
  refine Eq.trans ?_ ((p.app _ e).map_comp _ _)
  exact congrArg (p.app _ e).map (Subsingleton.elim _ _)

/-- Chains in `B / c` are determined by their underlying chain and last structure arrow. -/
lemma chain_ext {c : B} {m : ℕ} {y y' : ComposableArrows (Over c) m} (hf : y ⋙ Over.forget c = y' ⋙ Over.forget c)
    (hl : (y.obj (Fin.last m)).hom = eqToHom (congrArg (fun z => z.obj (Fin.last m)) hf) ≫ (y'.obj (Fin.last m)).hom) :
    y = y' := by
  rw [eq_overChain y, eq_overChain y', overChain_congr hf]
  congr 1
  rw [hl, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Transport of a pair along an equality of base objects. -/
lemma eqToHom_app_pair2' {c c' : B} (hc : c = c') {m : ℕ} {e e' : E _⦋m⦌} (he : e = e')
    (y : ComposableArrows (Over c) m) (hy) (y' : ComposableArrows (Over c') m) (hy')
    (hl0 : (y.obj (Fin.last m)).left = (y'.obj (Fin.last m)).left)
    (hlast : (y.obj (Fin.last m)).hom ≫ eqToHom hc = eqToHom hl0 ≫ (y'.obj (Fin.last m)).hom)
    (h : (LBFunctor p).obj c = (LBFunctor p).obj c') :
    (eqToHom h).app _ (pair2 p e y hy) = pair2 p e' y' hy' := by
  subst hc he
  simp only [eqToHom_refl, NatTrans.id_app]
  change pair2 p e y hy = pair2 p e y' hy'
  refine pair2_ext p rfl (chain_ext (hy.trans hy'.symm) ?_) hy hy'
  simpa using hlast

/-- Maps of a restricted chain against transports. -/
lemma whisker_map_eqToHom {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x' : ComposableArrows B n) (x : ComposableArrows B m)
    (hx : x = x'.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor) {k₁ k₂ : Fin (m + 1)} (g : k₁ ⟶ k₂)
    {k₁' k₂' : Fin (n + 1)} (g' : k₁' ⟶ k₂') (e₁ : θ.toOrderHom k₁ = k₁') (e₂ : θ.toOrderHom k₂ = k₂')
    (h₁ : x'.obj k₁' = x.obj k₁) (h₂ : x'.obj k₂' = x.obj k₂) :
    x'.map g' ≫ eqToHom h₂ = eqToHom h₁ ≫ x.map g := by
  subst hx e₁ e₂
  change x'.map g' ≫ 𝟙 _ = 𝟙 _ ≫ x'.map _
  rw [Category.comp_id, Category.id_comp]
  exact congrArg x'.map (Subsingleton.elim g' _)

lemma whisker_map_eqToHom₂ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x' : ComposableArrows B n) (x : ComposableArrows B m)
    (hx : x = x'.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor) {k₁ k k₂ : Fin (m + 1)} (g₁ : k₁ ⟶ k)
    (g₂ : k ⟶ k₂) {k₁' k' k₂' : Fin (n + 1)} (g₁' : k₁' ⟶ k') (g₂' : k' ⟶ k₂') (e₁ : θ.toOrderHom k₁ = k₁')
    (e₂ : θ.toOrderHom k₂ = k₂') (h₁ : x'.obj k₁' = x.obj k₁) (h₂ : x'.obj k₂' = x.obj k₂) :
    (x'.map g₁' ≫ x'.map g₂') ≫ eqToHom h₂ = eqToHom h₁ ≫ (x.map g₁ ≫ x.map g₂) := by
  rw [← x'.map_comp, ← x.map_comp]
  exact whisker_map_eqToHom θ x' x hx _ _ e₁ e₂ h₁ h₂

/-- **The unit simplex** `η(e)`. -/
noncomputable def unitS {n : ℕ} (e : E _⦋n⦌) : RelNerve.Simp (LBFunctor p) n where
  b := p.app _ e
  y J hJ := lab p e J hJ
  compat I J hI hJ h := lab_compat p e I J hI hJ h

lemma comp_eqToHom_ext {X X' Y Z : SSet.{u}} (R : X ⟶ X') (L : X' ⟶ Y) (G : X ⟶ Z) (h : Y = Z)
    (H : ∀ V x, (eqToHom h).app V (L.app V (R.app V x)) = G.app V x) : G = (R ≫ L) ≫ eqToHom h :=
  NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun x => (H V x).symm)

lemma comp_eqToHom_ext2 {X X' Y Z W : SSet.{u}} (R : X ⟶ X') (L : X' ⟶ Y) (G : X ⟶ W) (h₁ : Y = Z) (h₂ : Z = W)
    (H : ∀ V x, (eqToHom (h₁.trans h₂)).app V (L.app V (R.app V x)) = G.app V x) :
    G = (R ≫ L ≫ eqToHom h₁) ≫ eqToHom h₂ := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.comp_id]
  exact comp_eqToHom_ext R L G rfl H

lemma p_restr {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : E _⦋n⦌) :
    p.app _ (E.map θ.op e) = (p.app _ e).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor :=
  NatTrans.naturality_apply p θ.op e

/-- **Naturality of the unit simplices.** -/
lemma unitS_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : E _⦋n⦌) :
    unitS p (E.map θ.op e) = mapSimp (LBFunctor p) θ (unitS p e) := by
  refine Simp.ext' (p_restr p θ e) fun J hJ => ?_
  refine comp_eqToHom_ext2 (restr θ J) (lab p e _ _) (lab p (E.map θ.op e) J hJ) _ _ fun V α => ?_
  rw [lab_app, lab_app]
  have he : E.map (stdSimplex.objEquiv ((restr θ J).app V α).1).op e =
      E.map (stdSimplex.objEquiv α.1).op (E.map θ.op e) := by
    rw [← Functor.map_comp_apply]
    rfl
  refine eqToHom_app_pair2' p ?_ he _ _ _ _
    (congrArg (fun x => x.obj (Fin.last _)) ((labChain_forget p e _ _ _).trans
      ((congrArg (p.app _) he).trans (labChain_forget p (E.map θ.op e) J hJ α).symm))) ?_ _
  · exact (congrArg (p.app _ e).obj (max'_image_eq θ J hJ)).trans
      (congrArg (fun x => x.obj (J.max' hJ)) (p_restr p θ e)).symm
  · change ((p.app _ e).map _ ≫ (p.app _ e).map _) ≫ eqToHom _ = eqToHom _ ≫
      ((p.app _ (E.map θ.op e)).map _ ≫ (p.app _ (E.map θ.op e)).map _)
    exact whisker_map_eqToHom₂ θ _ _ (p_restr p θ e) _ _ _ _ rfl (max'_image_eq θ J hJ).symm _ _

/-- **The unit** `η : E → R_B(L_B E)`. -/
noncomputable def unit : E ⟶ RN (LBFunctor p) where
  app U := ↾fun e => (unitS p (n := U.unop.len) e : RelNerve.Simp (LBFunctor p) U.unop.len)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun e => unitS_map p θ.unop e

lemma unit_app {n : ℕ} (e : E _⦋n⦌) : (unit p).app _ e = unitS p e := rfl

/-- **The unit lies over `N B`.** -/
lemma unit_proj : unit p ≫ proj (LBFunctor p) = p := rfl

end CommaRect

end StableAdams.SectionedFibrationClassification
