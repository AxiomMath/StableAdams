module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Base change of descent data (R1, part 1)

For a commutative square `u ≫ p = p' ≫ g`
(`u : X' ⟶ X`, `p : X ⟶ Z`, `p' : X' ⟶ Z'`, `g : Z' ⟶ Z`):

* `act`: the action of a gluing map `θ : p₁^* V ⟶ p₂^* V` on points, and the pointwise forms of the diagonal and
  cocycle conditions (`Datum.act_diag`, `Datum.act_cocycle`, `diag_of_act`, `cocycle_of_act`) and of the
  compatibility of morphisms (`comm_iff_act`);
* `uR`, `uT`: the induced maps of double and triple fibre products;
* `Datum.pull`: the pulled-back datum (`(pullFE u).obj D.V`, the gluing iso `pullθ` on `R p'` built from the `cmp`
  identifications and `(pb uR).mapIso D.θ`, and the diagonal/cocycle conditions);
* `pullDatum : Datum p ⥤ Datum p'`, acting on morphisms by `pullFE u`;
* `canPull U : (pullDatum).obj (can p U) ≅ can p' ((pullFE g).obj U)`, built from the identification
  `canPullV` of the underlying objects and its descent compatibility `canPull_comm`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

@[reassoc (attr := simp)]
lemma cmp_inv_left_fst {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) (h : W ⟶ Y) (hgf : g ≫ f = h) (V : Over Y) :
    (cmp g f h hgf V).inv.left ≫ pullback.fst _ _ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by rw [pullback.condition, Category.assoc, hgf]) := by
  simp [cmp]

@[reassoc (attr := simp)]
lemma cmp_inv_left_snd {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) (h : W ⟶ Y) (hgf : g ≫ f = h) (V : Over Y) :
    (cmp g f h hgf V).inv.left ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [cmp]

@[reassoc (attr := simp)]
lemma lift_pb_map_left {X Y W : Scheme.{u}} (f : X ⟶ Y) {V V' : Over Y} (φ : V ⟶ V') (v : W ⟶ V.left) (x : W ⟶ X)
    (h : v ≫ V.hom = x ≫ f) :
    pullback.lift v x h ≫ ((pb f).map φ).left = pullback.lift (v ≫ φ.left) x (by simp [h]) := by
  apply pullback.hom_ext <;> simp

/-- Maps between pullbacks of `V` over `X` are determined by their first component. -/
lemma pb_hom_ext {X Y : Scheme.{u}} {a b : Y ⟶ X} {V V' : Over X} (f f' : (pb a).obj V ⟶ (pb b).obj V')
    (h : f.left ≫ pullback.fst V'.hom b = f'.left ≫ pullback.fst V'.hom b) : f = f' := by
  ext : 1
  exact pullback.hom_ext h ((Over.w f).trans (Over.w f').symm)

/-! ### The action of a gluing map on points -/

section act

variable {X Z : Scheme.{u}} {p : X ⟶ Z} (V : Over X) (θ : (pb (p₁ p)).obj V ⟶ (pb (p₂ p)).obj V)

/-- The action `(v, r) ↦ θ(v, r)` of `θ : p₁^* V ⟶ p₂^* V` on `W`-points. -/
noncomputable def act {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p) :
    W ⟶ V.left :=
  pullback.lift v r h ≫ θ.left ≫ pullback.fst V.hom (p₂ p)

@[reassoc (attr := simp)]
lemma act_hom {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p) :
    act V θ v r h ≫ V.hom = r ≫ p₂ p := by
  have hw : θ.left ≫ pullback.snd V.hom (p₂ p) = pullback.snd V.hom (p₁ p) := Over.w θ
  simp only [act, Category.assoc, pullback.condition]
  rw [reassoc_of% hw, pullback.lift_snd_assoc]

@[reassoc]
lemma comp_act {W W' : Scheme.{u}} (w : W' ⟶ W) (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p) :
    w ≫ act V θ v r h = act V θ (w ≫ v) (w ≫ r) (by simp [h]) := by
  simp only [act]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

lemma act_congr {W : Scheme.{u}} {v v' : W ⟶ V.left} {r r' : W ⟶ R p} {h : v ≫ V.hom = r ≫ p₁ p}
    (hv : v = v') (hr : r = r') :
    act V θ v r h = act V θ v' r' (by subst hv hr; exact h) := by
  subst hv hr; rfl

lemma left_fst_eq_act : θ.left ≫ pullback.fst V.hom (p₂ p) =
    act V θ (pullback.fst V.hom (p₁ p)) (pullback.snd V.hom (p₁ p)) pullback.condition := by
  simp only [act]
  rw [show pullback.lift (pullback.fst V.hom (p₁ p)) (pullback.snd V.hom (p₁ p)) pullback.condition = 𝟙 _ by
    apply pullback.hom_ext <;> simp, Category.id_comp]

/-- The first component of the transported pullback `tr`. -/
@[reassoc (attr := simp)]
lemma tr_left_fst {Y : Scheme.{u}} (q : Y ⟶ R p) (a b : Y ⟶ X) (ha : q ≫ p₁ p = a) (hb : q ≫ p₂ p = b) :
    (tr V θ q a b ha hb).left ≫ pullback.fst V.hom b =
      act V θ (pullback.fst V.hom a) (pullback.snd V.hom a ≫ q)
        (by rw [pullback.condition, Category.assoc, ha]) := by
  simp only [tr, Over.comp_left, Category.assoc, cmp_hom_left_fst, act]
  simp only [pb_map_left, pullback.lift_fst_assoc, Category.assoc, cmp_inv_left_fst_assoc]

@[reassoc (attr := simp)]
lemma tr_left_snd {Y : Scheme.{u}} (q : Y ⟶ R p) (a b : Y ⟶ X) (ha : q ≫ p₁ p = a) (hb : q ≫ p₂ p = b) :
    (tr V θ q a b ha hb).left ≫ pullback.snd V.hom b = pullback.snd V.hom a :=
  Over.w (tr V θ q a b ha hb)

/-- **Pointwise diagonal condition ⇒ diagonal condition.** -/
lemma diag_of_act (H : ∀ {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p),
    r = v ≫ V.hom ≫ Δ p → act V θ v r h = v) :
    tr V θ (Δ p) (𝟙 X) (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  apply pb_hom_ext
  rw [tr_left_fst, Over.id_left, Category.id_comp]
  exact H _ _ _ (by rw [← Category.assoc, pullback.condition, Category.comp_id])

/-- **Pointwise cocycle condition ⇒ cocycle condition.** -/
lemma cocycle_of_act (H : ∀ {W : Scheme.{u}} (v : W ⟶ V.left) (t : W ⟶ T p) (h : v ≫ V.hom = t ≫ r₁ p),
    act V θ (act V θ v (t ≫ q₁₂ p) (by simpa using h)) (t ≫ q₂₃ p)
      (by rw [act_hom, Category.assoc, Category.assoc, q₂₃_p₁]) =
      act V θ v (t ≫ q₁₃ p) (by rw [h, Category.assoc, q₁₃_p₁])) :
    tr V θ (q₁₂ p) (r₁ p) (r₂ p) rfl rfl ≫ tr V θ (q₂₃ p) (r₂ p) (r₃ p) (q₂₃_p₁ p) rfl =
      tr V θ (q₁₃ p) (r₁ p) (r₃ p) (q₁₃_p₁ p) (q₁₃_p₂ p) := by
  apply pb_hom_ext
  rw [Over.comp_left, Category.assoc, tr_left_fst, tr_left_fst, comp_act]
  simp only [tr_left_fst, tr_left_snd_assoc]
  exact H _ _ pullback.condition

/-- **Morphisms commute with gluing maps iff they commute with the actions.** -/
lemma comm_iff_act {V' : Over X} (θ' : (pb (p₁ p)).obj V' ⟶ (pb (p₂ p)).obj V') (f : V ⟶ V') :
    (pb (p₁ p)).map f ≫ θ' = θ ≫ (pb (p₂ p)).map f ↔
      ∀ {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p),
        act V' θ' (v ≫ f.left) r (by simp [h]) = act V θ v r h ≫ f.left := by
  constructor
  · intro e W v r h
    have := congrArg (fun φ => pullback.lift v r h ≫ φ.left ≫ pullback.fst V'.hom (p₂ p)) e
    simp only [Over.comp_left, Category.assoc, lift_pb_map_left_assoc] at this
    simp only [pb_map_left, pullback.lift_fst] at this
    simpa only [act, Category.assoc] using this
  · intro H
    apply pb_hom_ext
    simp only [Over.comp_left, Category.assoc]
    rw [left_fst_eq_act V' θ', comp_act]
    simp only [pb_map_left, pullback.lift_fst, pullback.lift_snd]
    conv_rhs => rw [← Category.assoc, left_fst_eq_act]
    exact H _ _ _

/-- Composites with a gluing map, as actions. -/
@[reassoc]
lemma comp_left_fst_eq_act {W : Scheme.{u}} (k : W ⟶ ((pb (p₁ p)).obj V).left) :
    k ≫ θ.left ≫ pullback.fst V.hom (p₂ p) =
      act V θ (k ≫ pullback.fst V.hom (p₁ p)) (k ≫ pullback.snd V.hom (p₁ p))
        (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
  rw [left_fst_eq_act, comp_act]

end act

namespace Datum

variable {X Z : Scheme.{u}} {p : X ⟶ Z} (D : Datum p)

/-- **Pointwise diagonal condition** of a datum. -/
lemma act_diag {W : Scheme.{u}} (v : W ⟶ D.V.obj.left) (r : W ⟶ R p) (h : v ≫ D.V.obj.hom = r ≫ p₁ p)
    (hr : r = v ≫ D.V.obj.hom ≫ Δ p) : act D.V.obj D.θ.hom v r h = v := by
  subst hr
  have := congrArg (fun φ => pullback.lift v (v ≫ D.V.obj.hom) (by simp) ≫ φ.left ≫
    pullback.fst D.V.obj.hom (𝟙 X)) D.diag
  simp only [Over.id_left, pullback.lift_fst, tr_left_fst, comp_act,
    pullback.lift_snd_assoc] at this
  refine (act_congr _ _ rfl (by simp only [Category.assoc])).trans (this.trans ?_)
  erw [Category.id_comp, pullback.lift_fst]

/-- **Pointwise cocycle condition** of a datum. -/
lemma act_cocycle {W : Scheme.{u}} (v : W ⟶ D.V.obj.left) (t : W ⟶ T p) (r₁₂ r₂₃ r₁₃ : W ⟶ R p)
    (h₁₂ : r₁₂ = t ≫ q₁₂ p) (h₂₃ : r₂₃ = t ≫ q₂₃ p) (h₁₃ : r₁₃ = t ≫ q₁₃ p)
    (h : v ≫ D.V.obj.hom = r₁₂ ≫ p₁ p) (h' : act D.V.obj D.θ.hom v r₁₂ h ≫ D.V.obj.hom = r₂₃ ≫ p₁ p)
    (h'' : v ≫ D.V.obj.hom = r₁₃ ≫ p₁ p) :
    act D.V.obj D.θ.hom (act D.V.obj D.θ.hom v r₁₂ h) r₂₃ h' = act D.V.obj D.θ.hom v r₁₃ h'' := by
  subst h₁₂ h₂₃ h₁₃
  have hv : v ≫ D.V.obj.hom = t ≫ r₁ p := by rw [h, Category.assoc]
  have := congrArg (fun φ => pullback.lift v t hv ≫ φ.left ≫ pullback.fst D.V.obj.hom (r₃ p)) D.cocycle
  simp only [Over.comp_left, Category.assoc, tr_left_fst, comp_act, tr_left_fst_assoc, tr_left_snd_assoc,
    pullback.lift_fst, pullback.lift_snd_assoc] at this
  simpa only [comp_act, pullback.lift_fst, pullback.lift_snd_assoc] using this

/-- **Pointwise compatibility** of a morphism of data. -/
lemma Hom.act_comm {D D' : Datum p} (φ : D ⟶ D') {W : Scheme.{u}} (v : W ⟶ D.V.obj.left) (r : W ⟶ R p)
    (h : v ≫ D.V.obj.hom = r ≫ p₁ p) :
    act D'.V.obj D'.θ.hom (v ≫ (φ : Hom D D').f.hom.left) r (by simp [h]) =
      act D.V.obj D.θ.hom v r h ≫ (φ : Hom D D').f.hom.left :=
  (comm_iff_act D.V.obj D.θ.hom D'.θ.hom (φ : Hom D D').f.hom).1 (φ : Hom D D').comm v r h

/-- An isomorphism of finite étale objects commuting with the gluing maps is an isomorphism of data. -/
noncomputable def isoMk {D D' : Datum p} (e : D.V ≅ D'.V)
    (he : (pb (p₁ p)).map e.hom.hom ≫ D'.θ.hom = D.θ.hom ≫ (pb (p₂ p)).map e.hom.hom) : D ≅ D' where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by
    have h1 : (pb (p₁ p)).map e.hom.hom ≫ (pb (p₁ p)).map e.inv.hom = 𝟙 _ := by
      rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, e.hom_inv_id]; simp
    have h2 : (pb (p₂ p)).map e.hom.hom ≫ (pb (p₂ p)).map e.inv.hom = 𝟙 _ := by
      rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, e.hom_inv_id]; simp
    have h3 : (pb (p₂ p)).map e.inv.hom ≫ (pb (p₂ p)).map e.hom.hom = 𝟙 _ := by
      rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]; simp
    rw [← cancel_epi ((pb (p₁ p)).map e.hom.hom), reassoc_of% h1, reassoc_of% he, h2, Category.comp_id]⟩
  hom_inv_id := by ext : 1; exact e.hom_inv_id
  inv_hom_id := by ext : 1; exact e.inv_hom_id

@[simp] lemma isoMk_hom_f {D D' : Datum p} (e : D.V ≅ D'.V) (he) : ((isoMk e he).hom : Hom D D').f = e.hom := rfl

end Datum

/-! ### The base-change square -/

section square

variable {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
  (hsq : u ≫ p = p' ≫ g)

/-- The induced map `R p' ⟶ R p`. -/
noncomputable def uR : R p' ⟶ R p := pullback.map p' p' p p u u g hsq.symm hsq.symm

@[reassoc (attr := simp)] lemma uR_p₁ : uR u g hsq ≫ p₁ p = p₁ p' ≫ u := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma uR_p₂ : uR u g hsq ≫ p₂ p = p₂ p' ≫ u := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma Δ_uR : Δ p' ≫ uR u g hsq = u ≫ Δ p := by
  apply pullback.hom_ext <;> simp

/-- The induced map `T p' ⟶ T p`. -/
noncomputable def uT : T p' ⟶ T p :=
  pullback.map (p₂ p') (p₁ p') (p₂ p) (p₁ p) (uR u g hsq) (uR u g hsq) u (uR_p₂ u g hsq).symm
    (uR_p₁ u g hsq).symm

@[reassoc (attr := simp)] lemma uT_q₁₂ : uT u g hsq ≫ q₁₂ p = q₁₂ p' ≫ uR u g hsq := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma uT_q₂₃ : uT u g hsq ≫ q₂₃ p = q₂₃ p' ≫ uR u g hsq := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma uT_q₁₃ : uT u g hsq ≫ q₁₃ p = q₁₃ p' ≫ uR u g hsq := by
  apply pullback.hom_ext <;> simp [q₁₃]

/-- **The pulled-back gluing isomorphism** `p'₁^* u^* V ≅ p'₂^* u^* V` on `R p'`, after the `cmp` identifications. -/
noncomputable def pullθ (V : Over X) (θ : (pb (p₁ p)).obj V ≅ (pb (p₂ p)).obj V) :
    (pb (p₁ p')).obj ((pb u).obj V) ≅ (pb (p₂ p')).obj ((pb u).obj V) :=
  cmp (p₁ p') u (p₁ p' ≫ u) rfl V ≪≫ (cmp (uR u g hsq) (p₁ p) (p₁ p' ≫ u) (uR_p₁ u g hsq) V).symm ≪≫
    (pb (uR u g hsq)).mapIso θ ≪≫ cmp (uR u g hsq) (p₂ p) (p₂ p' ≫ u) (uR_p₂ u g hsq) V ≪≫
      (cmp (p₂ p') u (p₂ p' ≫ u) rfl V).symm

lemma pullθ_left_fst_fst (V : Over X) (θ : (pb (p₁ p)).obj V ≅ (pb (p₂ p)).obj V) :
    (pullθ u g hsq V θ).hom.left ≫ pullback.fst _ _ ≫ pullback.fst V.hom u =
      act V θ.hom (pullback.fst ((pb u).obj V).hom (p₁ p') ≫ pullback.fst V.hom u)
        (pullback.snd ((pb u).obj V).hom (p₁ p') ≫ uR u g hsq) (by
          show pullback.fst ((pb u).obj V).hom (p₁ p') ≫ pullback.fst V.hom u ≫ V.hom = _
          rw [pullback.condition]
          show (pullback.fst ((pb u).obj V).hom (p₁ p') ≫ ((pb u).obj V).hom) ≫ u = _
          rw [pullback.condition, Category.assoc, Category.assoc, uR_p₁]) := by
  simp only [pullθ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.comp_left, Category.assoc,
    cmp_inv_left_fst_assoc, cmp_hom_left_fst_assoc, pb_map_left, pullback.lift_fst_assoc,
    pullback.lift_fst, cmp_hom_left_fst]
  simp only [comp_left_fst_eq_act, comp_act, pullback.lift_fst, pullback.lift_snd, cmp_hom_left_fst,
    cmp_hom_left_snd_assoc]

lemma pull_act_cond (V : Over X) {W : Scheme.{u}} (v : W ⟶ ((pb u).obj V).left) (r : W ⟶ R p')
    (h : v ≫ ((pb u).obj V).hom = r ≫ p₁ p') :
    (v ≫ pullback.fst V.hom u) ≫ V.hom = (r ≫ uR u g hsq) ≫ p₁ p := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  erw [h]; rw [Category.assoc, Category.assoc, uR_p₁]

/-- **The action of the pulled-back gluing map**, first component. -/
@[reassoc (attr := simp)]
lemma act_pull_fst (V : Over X) (θ : (pb (p₁ p)).obj V ≅ (pb (p₂ p)).obj V) {W : Scheme.{u}}
    (v : W ⟶ ((pb u).obj V).left) (r : W ⟶ R p') (h : v ≫ ((pb u).obj V).hom = r ≫ p₁ p') :
    act ((pb u).obj V) (pullθ u g hsq V θ).hom v r h ≫ pullback.fst V.hom u =
      act V θ.hom (v ≫ pullback.fst _ _) (r ≫ uR u g hsq) (pull_act_cond u g hsq V v r h) := by
  have e : act ((pb u).obj V) (pullθ u g hsq V θ).hom v r h ≫ pullback.fst V.hom u =
      pullback.lift v r h ≫ (pullθ u g hsq V θ).hom.left ≫ pullback.fst _ _ ≫ pullback.fst V.hom u := by
    simp only [act, Category.assoc]
  rw [e]
  simp only [pullθ_left_fst_fst, comp_act, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

/-- **The action of the pulled-back gluing map**, second component. -/
@[reassoc (attr := simp)]
lemma act_pull_snd (V : Over X) (θ : (pb (p₁ p)).obj V ≅ (pb (p₂ p)).obj V) {W : Scheme.{u}}
    (v : W ⟶ ((pb u).obj V).left) (r : W ⟶ R p') (h : v ≫ ((pb u).obj V).hom = r ≫ p₁ p') :
    act ((pb u).obj V) (pullθ u g hsq V θ).hom v r h ≫ pullback.snd V.hom u = r ≫ p₂ p' :=
  act_hom ((pb u).obj V) (pullθ u g hsq V θ).hom v r h

/-- **The pulled-back descent datum.** -/
noncomputable def Datum.pull (D : Datum p) : Datum p' where
  V := (pullFE u).obj D.V
  θ := pullθ u g hsq D.V.obj D.θ
  diag := diag_of_act ((pb u).obj D.V.obj) (pullθ u g hsq D.V.obj D.θ).hom (fun v r h hr => by
    refine pullback.hom_ext (f := D.V.obj.hom) (g := u) ?_ ?_
    · rw [act_pull_fst]
      refine D.act_diag _ _ _ ?_
      subst hr
      simp only [Category.assoc, Δ_uR]
      erw [pullback.condition_assoc]
      rfl
    · rw [act_pull_snd]
      subst hr
      simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      rfl)
  cocycle := cocycle_of_act ((pb u).obj D.V.obj) (pullθ u g hsq D.V.obj D.θ).hom (fun v t h => by
    refine pullback.hom_ext (f := D.V.obj.hom) (g := u) ?_ ?_
    · simp only [act_pull_fst]
      exact D.act_cocycle _ (t ≫ uT u g hsq) _ _ _ (by simp) (by simp) (by simp) _ _ _
    · simp only [act_pull_snd]
      simp)

@[simp] lemma Datum.pull_V (D : Datum p) : (D.pull u g hsq).V = (pullFE u).obj D.V := rfl
@[simp] lemma Datum.pull_θ (D : Datum p) : (D.pull u g hsq).θ = pullθ u g hsq D.V.obj D.θ := rfl

/-- The pulled-back morphism commutes with the pulled-back gluing maps. -/
lemma pull_comm {D D' : Datum p} (f : D.V ⟶ D'.V)
    (hf : ∀ {W : Scheme.{u}} (v : W ⟶ D.V.obj.left) (r : W ⟶ R p) (h : v ≫ D.V.obj.hom = r ≫ p₁ p),
      act D'.V.obj D'.θ.hom (v ≫ f.hom.left) r (by simp [h]) = act D.V.obj D.θ.hom v r h ≫ f.hom.left) :
    (pb (p₁ p')).map ((pb u).map f.hom) ≫ (pullθ u g hsq D'.V.obj D'.θ).hom =
      (pullθ u g hsq D.V.obj D.θ).hom ≫ (pb (p₂ p')).map ((pb u).map f.hom) := by
  refine (comm_iff_act ((pb u).obj D.V.obj) _ _ ((pb u).map f.hom)).2 (fun v r h => ?_)
  refine pullback.hom_ext (f := D'.V.obj.hom) (g := u) ?_ ?_
  · simp only [act_pull_fst, act_pull_fst_assoc, Category.assoc, pb_map_left, pullback.lift_fst]
    have hf' := hf (v ≫ pullback.fst _ _) (r ≫ uR u g hsq) (pull_act_cond u g hsq _ v r h)
    simp only [Category.assoc] at hf'
    exact hf'
  · simp only [act_pull_snd, act_pull_snd_assoc, Category.assoc, pb_map_left, pullback.lift_snd]

/-- **Pullback of descent data** along the square, acting on morphisms by `pullFE u`. -/
noncomputable def pullHom {D D' : Datum p} (φ : D ⟶ D') : Datum.Hom (D.pull u g hsq) (D'.pull u g hsq) where
  f := (pullFE u).map (φ : Datum.Hom D D').f
  comm := pull_comm u g hsq (φ : Datum.Hom D D').f (fun v r h => Datum.Hom.act_comm φ v r h)

noncomputable def pullDatum : Datum p ⥤ Datum p' where
  obj D := D.pull u g hsq
  map {D D'} φ := pullHom u g hsq φ
  map_id D := by ext : 1; exact (pullFE u).map_id _
  map_comp φ ψ := by ext : 1; exact (pullFE u).map_comp _ _

@[simp] lemma pullDatum_obj (D : Datum p) : (pullDatum u g hsq).obj D = D.pull u g hsq := rfl
@[simp] lemma pullDatum_map_f {D D' : Datum p} (φ : D ⟶ D') :
    ((pullDatum u g hsq).map φ : Datum.Hom _ _).f = (pullFE u).map (φ : Datum.Hom D D').f := rfl

/-! ### Comparison with the canonical datum -/

/-- The action of the canonical gluing map. -/
lemma act_can (U : Over Z) {W : Scheme.{u}} (v : W ⟶ ((pb p).obj U).left) (r : W ⟶ R p)
    (h : v ≫ ((pb p).obj U).hom = r ≫ p₁ p) :
    act ((pb p).obj U) (canIso p U).hom v r h = pullback.lift (v ≫ pullback.fst U.hom p) (r ≫ p₂ p) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      erw [h]; rw [Category.assoc, Category.assoc, pullback.condition]) := by
  refine pullback.hom_ext (f := U.hom) (g := p) ?_ ?_
  · rw [pullback.lift_fst]
    simp only [act, canIso, Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc,
      cmp_inv_left_fst_assoc, pullback.lift_fst, cmp_hom_left_fst_assoc, pullback.lift_fst_assoc]
    simp [cmp]
  · rw [pullback.lift_snd]; exact act_hom _ _ v r h

/-- The identification `u^* p^* U ≅ p'^* g^* U` over `X'`. -/
noncomputable def canPullOver (U : Over Z) : (pb u).obj ((pb p).obj U) ≅ (pb p').obj ((pb g).obj U) :=
  cmp u p (u ≫ p) rfl U ≪≫ (cmp p' g (u ≫ p) hsq.symm U).symm

@[reassoc (attr := simp)]
lemma canPullOver_hom_left_fst_fst (U : Over Z) :
    (canPullOver u g hsq U).hom.left ≫ pullback.fst ((pb g).obj U).hom p' ≫ pullback.fst U.hom g =
      pullback.fst ((pb p).obj U).hom u ≫ pullback.fst U.hom p := by
  simp [canPullOver, cmp]

@[reassoc (attr := simp)]
lemma canPullOver_hom_left_fst_snd (U : Over Z) :
    (canPullOver u g hsq U).hom.left ≫ pullback.fst ((pb g).obj U).hom p' ≫ pullback.snd U.hom g =
      pullback.snd ((pb p).obj U).hom u ≫ p' := by
  simp [canPullOver, cmp]

@[reassoc (attr := simp)]
lemma canPullOver_hom_left_snd (U : Over Z) :
    (canPullOver u g hsq U).hom.left ≫ pullback.snd ((pb g).obj U).hom p' = pullback.snd ((pb p).obj U).hom u := by
  simp [canPullOver, cmp]

/-- The identification of finite étale objects `u^* p^* U ≅ p'^* g^* U`. -/
noncomputable def canPullV (U : FiniteEtaleOver Z) :
    (pullFE u).obj ((pullFE p).obj U) ≅ (pullFE p').obj ((pullFE g).obj U) :=
  ObjectProperty.isoMk _ (canPullOver u g hsq U.obj)

@[simp] lemma canPullV_hom_hom (U : FiniteEtaleOver Z) :
    (canPullV u g hsq U).hom.hom = (canPullOver u g hsq U.obj).hom := rfl

lemma canPull_comm (U : FiniteEtaleOver Z) :
    (pb (p₁ p')).map (canPullOver u g hsq U.obj).hom ≫ (canIso p' ((pb g).obj U.obj)).hom =
      (pullθ u g hsq ((pb p).obj U.obj) (canIso p U.obj)).hom ≫ (pb (p₂ p')).map (canPullOver u g hsq U.obj).hom := by
  refine (comm_iff_act ((pb u).obj ((pb p).obj U.obj)) _ _ (canPullOver u g hsq U.obj).hom).2 (fun v r h => ?_)
  rw [act_can]
  refine pullback.hom_ext (f := ((pb g).obj U.obj).hom) (g := p') ?_ ?_
  · rw [pullback.lift_fst]
    refine pullback.hom_ext (f := U.obj.hom) (g := g) ?_ ?_
    · simp only [Category.assoc, canPullOver_hom_left_fst_fst, act_pull_fst_assoc]
      rw [act_can, pullback.lift_fst, Category.assoc]
    · simp only [Category.assoc, canPullOver_hom_left_fst_snd, act_pull_snd_assoc]
      have h' : v ≫ pullback.snd ((pb p).obj U.obj).hom u = r ≫ p₁ p' := h
      rw [← Category.assoc, h']
      simp only [Category.assoc, pullback.condition]
  · rw [pullback.lift_snd, Category.assoc, canPullOver_hom_left_snd]
    exact (act_pull_snd u g hsq _ _ v r h).symm

/-- **The comparison of the pulled-back canonical datum with the canonical datum of the base change.** -/
noncomputable def canPull (U : FiniteEtaleOver Z) :
    (pullDatum u g hsq).obj (can p U) ≅ can p' ((pullFE g).obj U) :=
  Datum.isoMk (canPullV u g hsq U) (canPull_comm u g hsq U)

end square

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
