module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Coproduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.MapDescent
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transitivity of effective descent (Lemma Comp)

* `ActDiag`, `ActCocycle`, `isoOfAct`: a gluing map satisfying the pointwise diagonal and cocycle conditions is an
  isomorphism (inverse through the swap of `R p`), with `diag_of_actDiag`, `cocycle_of_actCocycle`;
* for `D : Datum (p' ≫ g)` and an effectivity iso `α : can p' U' ≅ D|_{p'}`: the candidate gluing map `θUpt` on
  points of `R (p' ≫ g)`, its diagonal/cocycle identities and independence of the lift (`θUpt_indep`), its descent
  along the finite surjective `R (p' ≫ g) ⟶ R g` (`exists_θU`, `descend_map`), and the descended datum
  `descDatum α : Datum g`;
* `eV`, `eV_comm`: for `γ : can g U ≅ descDatum α`, the isomorphism `can (p' ≫ g) U ≅ D`;
* **`essSurj_comp_of_essSurj`**: effectivity along a finite surjective `p'` and along `g` implies effectivity along
  `p' ≫ g`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### Pointwise diagonal and cocycle conditions, and invertibility -/

section actIso

variable {X Z : Scheme.{u}} {p : X ⟶ Z} (V : Over X) (θ : (pb (p₁ p)).obj V ⟶ (pb (p₂ p)).obj V)

/-- The pointwise diagonal condition. -/
def ActDiag : Prop :=
  ∀ {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p) (h : v ≫ V.hom = r ≫ p₁ p),
    r = v ≫ V.hom ≫ Δ p → act V θ v r h = v

/-- The pointwise cocycle condition, on arbitrary composable points of `R p`. -/
def ActCocycle : Prop :=
  ∀ {W : Scheme.{u}} (v : W ⟶ V.left) (r₁₂ r₂₃ r₁₃ : W ⟶ R p) (h : v ≫ V.hom = r₁₂ ≫ p₁ p)
    (h' : act V θ v r₁₂ h ≫ V.hom = r₂₃ ≫ p₁ p) (h'' : v ≫ V.hom = r₁₃ ≫ p₁ p),
    r₁₃ ≫ p₂ p = r₂₃ ≫ p₂ p → act V θ (act V θ v r₁₂ h) r₂₃ h' = act V θ v r₁₃ h''

lemma Datum.actCocycle {D : Datum p} : ActCocycle D.V.obj D.θ.hom := by
  intro W v r₁₂ r₂₃ r₁₃ h h' h'' h₃
  have hc : r₁₂ ≫ p₂ p = r₂₃ ≫ p₁ p := by rw [← h', act_hom]
  let t : W ⟶ T p := pullback.lift r₁₂ r₂₃ hc
  refine D.act_cocycle v t r₁₂ r₂₃ r₁₃ (by simp [t]) (by simp [t]) ?_ h h' h''
  apply pullback.hom_ext
  · rw [Category.assoc, q₁₃_p₁, ← h'', h]; simp [t]
  · rw [Category.assoc, q₁₃_p₂, h₃]; simp [t]

/-- The swap of the two factors of `R p`. -/
noncomputable abbrev swapR (p : X ⟶ Z) : R p ⟶ R p := pullback.lift (p₂ p) (p₁ p) pullback.condition.symm

/-- The inverse of a gluing map satisfying the pointwise diagonal and cocycle conditions. -/
noncomputable def invθ : (pb (p₂ p)).obj V ⟶ (pb (p₁ p)).obj V :=
  Over.homMk (pullback.lift
    (act V θ (pullback.fst V.hom (p₂ p)) (pullback.snd V.hom (p₂ p) ≫ swapR p) (by
      rw [pullback.condition, Category.assoc, pullback.lift_fst]))
    (pullback.snd V.hom (p₂ p)) (by
      rw [act_hom, Category.assoc, pullback.lift_snd])) (by simp)

variable {V θ}

lemma invθ_left_fst : (invθ V θ).left ≫ pullback.fst V.hom (p₁ p) =
    act V θ (pullback.fst V.hom (p₂ p)) (pullback.snd V.hom (p₂ p) ≫ swapR p) (by
      rw [pullback.condition, Category.assoc, pullback.lift_fst]) := by
  simp [invθ]

lemma act_swap_act (hd : ActDiag V θ) (hc : ActCocycle V θ) {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p)
    (h : v ≫ V.hom = r ≫ p₁ p) :
    act V θ (act V θ v r h) (r ≫ swapR p) (by rw [act_hom, Category.assoc, pullback.lift_fst]) = v := by
  rw [hc v r (r ≫ swapR p) (v ≫ V.hom ≫ Δ p) h _ (by simp)
    (by simp [h])]
  exact hd _ _ _ rfl

lemma act_act_swap (hd : ActDiag V θ) (hc : ActCocycle V θ) {W : Scheme.{u}} (v : W ⟶ V.left) (r : W ⟶ R p)
    (h : v ≫ V.hom = r ≫ p₂ p) :
    act V θ (act V θ v (r ≫ swapR p) (by rw [h, Category.assoc, pullback.lift_fst])) r
      (by rw [act_hom, Category.assoc, pullback.lift_snd]) = v := by
  rw [hc v (r ≫ swapR p) r (v ≫ V.hom ≫ Δ p) _ _ (by simp)
    (by rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, h])]
  exact hd _ _ _ rfl

/-- A gluing map satisfying the pointwise diagonal and cocycle conditions is an isomorphism. -/
noncomputable def isoOfAct (hd : ActDiag V θ) (hc : ActCocycle V θ) :
    (pb (p₁ p)).obj V ≅ (pb (p₂ p)).obj V where
  hom := θ
  inv := invθ V θ
  hom_inv_id := by
    apply pb_hom_ext
    rw [Over.comp_left, Category.assoc, invθ_left_fst, comp_act, Over.id_left, Category.id_comp]
    have hw : θ.left ≫ pullback.snd V.hom (p₂ p) = pullback.snd V.hom (p₁ p) := Over.w θ
    rw [act_congr V θ (left_fst_eq_act V θ) (by rw [← Category.assoc, hw])]
    exact act_swap_act hd hc _ _ _
  inv_hom_id := by
    apply pb_hom_ext
    rw [Over.comp_left, Category.assoc, comp_left_fst_eq_act, Over.id_left, Category.id_comp]
    have hw : (invθ V θ).left ≫ pullback.snd V.hom (p₁ p) = pullback.snd V.hom (p₂ p) := Over.w (invθ V θ)
    rw [act_congr V θ invθ_left_fst hw]
    exact act_act_swap hd hc _ _ pullback.condition

@[simp] lemma isoOfAct_hom (hd : ActDiag V θ) (hc : ActCocycle V θ) : (isoOfAct hd hc).hom = θ := rfl

lemma diag_of_actDiag (hd : ActDiag V θ) : tr V θ (Δ p) (𝟙 X) (𝟙 X) (by simp) (by simp) = 𝟙 _ :=
  diag_of_act V θ (fun v r h hr => hd v r h hr)

lemma cocycle_of_actCocycle (hc : ActCocycle V θ) :
    tr V θ (q₁₂ p) (r₁ p) (r₂ p) rfl rfl ≫ tr V θ (q₂₃ p) (r₂ p) (r₃ p) (q₂₃_p₁ p) rfl =
      tr V θ (q₁₃ p) (r₁ p) (r₃ p) (q₁₃_p₁ p) (q₁₃_p₂ p) :=
  cocycle_of_act V θ (fun v t h => hc _ _ _ _ _ _ _ (by rw [Category.assoc, q₁₃_p₂]; rfl))

end actIso

/-! ### Transitivity -/

section comp

variable {X' S' S : Scheme.{u}} (p' : X' ⟶ S') (g : S' ⟶ S)

lemma sqId : 𝟙 X' ≫ (p' ≫ g) = p' ≫ g := Category.id_comp _
lemma sqK : p' ≫ g = (p' ≫ g) ≫ 𝟙 S := (Category.comp_id _).symm

/-- The kernel pair of `p'` inside that of `p' ≫ g`. -/
noncomputable abbrev jRc : R p' ⟶ R (p' ≫ g) := uR (𝟙 X') g (sqId p' g)
/-- The kernel pair of `p' ≫ g` maps to that of `g`. -/
noncomputable abbrev kRc : R (p' ≫ g) ⟶ R g := uR p' (𝟙 S) (sqK p' g)

instance isFinite_kRc [IsFinite p'] : IsFinite (kRc p' g) :=
  MorphismProperty.pullbackMap (P := @IsFinite) (f := p' ≫ g) (g := p' ≫ g) (f' := g) (g' := g)
    (inferInstanceAs (IsFinite p')) (inferInstanceAs (IsFinite p')) rfl rfl

instance surjective_kRc [Surjective p'] : Surjective (kRc p' g) :=
  MorphismProperty.pullbackMap (P := @Surjective) (f := p' ≫ g) (g := p' ≫ g) (f' := g) (g' := g)
    (inferInstanceAs (Surjective p')) (inferInstanceAs (Surjective p')) rfl rfl

variable {p' g} {D : Datum (p' ≫ g)} {U' : FiniteEtaleOver S'}
  (α : can p' U' ≅ (pullDatum (𝟙 X') g (sqId p' g)).obj D)

/-- The identification `p'^* U' ⟶ V` over `X'`. -/
noncomputable def aM : pullback U'.obj.hom p' ⟶ D.V.obj.left :=
  (α.hom : Datum.Hom _ _).f.hom.left ≫ pullback.fst D.V.obj.hom (𝟙 X')

/-- Its inverse `V ⟶ p'^* U'`. -/
noncomputable def bM : D.V.obj.left ⟶ pullback U'.obj.hom p' :=
  pullback.lift (f := D.V.obj.hom) (g := 𝟙 X') (𝟙 _) D.V.obj.hom (by simp) ≫ (α.inv : Datum.Hom _ _).f.hom.left

@[reassoc (attr := simp)]
lemma aM_hom : aM α ≫ D.V.obj.hom = pullback.snd U'.obj.hom p' := by
  have hw : (α.hom : Datum.Hom _ _).f.hom.left ≫ pullback.snd D.V.obj.hom (𝟙 X') = pullback.snd U'.obj.hom p' :=
    Over.w (α.hom : Datum.Hom _ _).f.hom
  rw [aM, Category.assoc, pullback.condition, Category.comp_id, hw]

@[reassoc (attr := simp)]
lemma bM_snd : bM α ≫ pullback.snd U'.obj.hom p' = D.V.obj.hom := by
  have hw : (α.inv : Datum.Hom _ _).f.hom.left ≫ pullback.snd U'.obj.hom p' = pullback.snd D.V.obj.hom (𝟙 X') :=
    Over.w (α.inv : Datum.Hom _ _).f.hom
  rw [bM, Category.assoc, hw, pullback.lift_snd]

@[reassoc (attr := simp)]
lemma bM_aM : bM α ≫ aM α = 𝟙 _ := by
  have e : (α.inv : Datum.Hom _ _).f.hom.left ≫ (α.hom : Datum.Hom _ _).f.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, ← Datum.comp_f, α.inv_hom_id]; rfl
  rw [bM, aM, Category.assoc, reassoc_of% e, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma aM_bM : aM α ≫ bM α = 𝟙 _ := by
  have e : (α.hom : Datum.Hom _ _).f.hom.left ≫ (α.inv : Datum.Hom _ _).f.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, ← Datum.comp_f, α.hom_inv_id]; rfl
  have e' : pullback.fst D.V.obj.hom (𝟙 X') ≫ pullback.lift (f := D.V.obj.hom) (g := 𝟙 X') (𝟙 _) D.V.obj.hom
      (by simp) = 𝟙 _ := by
    apply pullback.hom_ext
    · simp
    · simp [pullback.condition]
  rw [bM, aM, Category.assoc, reassoc_of% e', e]; rfl

/-- **Compatibility of `α` with the gluing maps**, pointwise. -/
lemma aM_act {W : Scheme.{u}} (z : W ⟶ pullback U'.obj.hom p') (r' : W ⟶ R p')
    (hz : z ≫ pullback.snd U'.obj.hom p' = r' ≫ p₁ p') :
    pullback.lift (z ≫ pullback.fst _ _) (r' ≫ p₂ p') (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.assoc, Category.assoc,
          pullback.condition]) ≫ aM α =
      act D.V.obj D.θ.hom (z ≫ aM α) (r' ≫ jRc p' g) (by
        rw [Category.assoc, aM_hom, hz, Category.assoc, uR_p₁, Category.comp_id]) := by
  have H := Datum.Hom.act_comm α.hom z r' hz
  have H' := congrArg (· ≫ pullback.fst D.V.obj.hom (𝟙 X')) H
  change act ((pb (𝟙 X')).obj D.V.obj) (pullθ (𝟙 X') g (sqId p' g) D.V.obj D.θ).hom _ r' _ ≫ _ =
    act ((pb p').obj U'.obj) (canIso p' U'.obj).hom z r' hz ≫ _ ≫ _ at H'
  rw [act_pull_fst, act_can] at H'
  unfold aM
  exact H'.symm.trans (act_congr _ _ (by simp only [Category.assoc]) rfl)

/-- **The fact `F`**: transporting a point `w` of `V` along the kernel pair of `p'`. -/
lemma aM_lift_bM {W : Scheme.{u}} (w : W ⟶ D.V.obj.left) (y : W ⟶ X')
    (hy : (w ≫ D.V.obj.hom) ≫ p' = y ≫ p') :
    pullback.lift (w ≫ bM α ≫ pullback.fst _ _) y (by
        simp only [Category.assoc, pullback.condition, bM_snd_assoc]; simpa using hy) ≫ aM α =
      act D.V.obj D.θ.hom w (pullback.lift (w ≫ D.V.obj.hom) y hy ≫ jRc p' g) (by
        simp) := by
  have := aM_act α (w ≫ bM α) (pullback.lift (w ≫ D.V.obj.hom) y hy) (by simp)
  refine (Eq.trans ?_ this).trans (act_congr _ _ (by simp) rfl)
  congr 1
  apply pullback.hom_ext <;> simp

/-- **The candidate descended gluing map** on points `(c, r)`, `r` a point of `R (p' ≫ g)` lifting the base point
of `c`: `c ↦ pr₁ (b (θ (a (c, r₁), r)))`. -/
noncomputable def θUpt {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') : W ⟶ U'.obj.left :=
  act D.V.obj D.θ.hom (pullback.lift c (r ≫ p₁ (p' ≫ g)) (by rw [hc, Category.assoc]) ≫ aM α) r (by simp) ≫
    bM α ≫ pullback.fst _ _

lemma θUpt_congr {W : Scheme.{u}} {c c' : W ⟶ U'.obj.left} {r r' : W ⟶ R (p' ≫ g)}
    {hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p'} (e : c = c') (e' : r = r') :
    θUpt α c r hc = θUpt α c' r' (by subst e e'; exact hc) := by
  subst e e'; rfl

@[reassoc (attr := simp)]
lemma θUpt_hom {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') :
    θUpt α c r hc ≫ U'.obj.hom = r ≫ p₂ (p' ≫ g) ≫ p' := by
  simp only [θUpt, Category.assoc, pullback.condition, bM_snd_assoc, act_hom_assoc]

lemma comp_θUpt {W W' : Scheme.{u}} (w : W' ⟶ W) (c : W ⟶ U'.obj.left) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') :
    w ≫ θUpt α c r hc = θUpt α (w ≫ c) (w ≫ r) (by rw [Category.assoc, hc, Category.assoc]) := by
  simp only [θUpt]
  rw [comp_act_assoc]
  congr 1
  refine act_congr _ _ ?_ rfl
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

lemma θUpt_of_eq {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') (v : W ⟶ D.V.obj.left)
    (hv : pullback.lift c (r ≫ p₁ (p' ≫ g)) (by rw [hc, Category.assoc]) ≫ aM α = v) :
    θUpt α c r hc = act D.V.obj D.θ.hom v r (by rw [← hv]; simp) ≫ bM α ≫ pullback.fst _ _ := by
  subst hv; rfl

/-- **Lemma D**: over the kernel pair of `p'` the candidate map is the identity. -/
lemma θUpt_diag {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') (hr : r ≫ p₁ (p' ≫ g) ≫ p' = r ≫ p₂ (p' ≫ g) ≫ p') :
    θUpt α c r hc = c := by
  let r' : W ⟶ R p' := pullback.lift (r ≫ p₁ (p' ≫ g)) (r ≫ p₂ (p' ≫ g)) (by simpa only [Category.assoc] using hr)
  have hrr : r = r' ≫ jRc p' g := by
    apply pullback.hom_ext <;> simp [r']
  let z : W ⟶ pullback U'.obj.hom p' := pullback.lift c (r ≫ p₁ (p' ≫ g)) (by rw [hc, Category.assoc])
  have H := aM_act α z r' (by simp [z, r'])
  simp only [θUpt]
  rw [act_congr _ _ rfl hrr, ← H]
  simp [z]

/-- **Lemma G**: the cocycle identity of the candidate map. -/
lemma θUpt_cocycle {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r₁₂ r₂₃ r₁₃ : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r₁₂ ≫ p₁ (p' ≫ g) ≫ p')
    (h₁₂ : r₁₂ ≫ p₂ (p' ≫ g) ≫ p' = r₂₃ ≫ p₁ (p' ≫ g) ≫ p')
    (h₁₃ : r₁₃ ≫ p₁ (p' ≫ g) = r₁₂ ≫ p₁ (p' ≫ g)) (h₁₃' : r₁₃ ≫ p₂ (p' ≫ g) = r₂₃ ≫ p₂ (p' ≫ g)) :
    θUpt α (θUpt α c r₁₂ hc) r₂₃ (by rw [θUpt_hom, h₁₂]) =
      θUpt α c r₁₃ (by rw [reassoc_of% h₁₃, hc]) := by
  let z : W ⟶ pullback U'.obj.hom p' := pullback.lift c (r₁₂ ≫ p₁ (p' ≫ g)) (by rw [hc, Category.assoc])
  let w := act D.V.obj D.θ.hom (z ≫ aM α) r₁₂ (by simp [z])
  have hw : w ≫ D.V.obj.hom = r₁₂ ≫ p₂ (p' ≫ g) := act_hom _ _ _ _ _
  have hy : (w ≫ D.V.obj.hom) ≫ p' = r₂₃ ≫ p₁ (p' ≫ g) ≫ p' := by
    rw [hw, Category.assoc, h₁₂]
  have hF := aM_lift_bM α w (r₂₃ ≫ p₁ (p' ≫ g)) (by simpa only [Category.assoc] using hy)
  have hm : (r₁₂ ≫ p₂ (p' ≫ g)) ≫ p' ≫ g = (r₂₃ ≫ p₂ (p' ≫ g)) ≫ p' ≫ g := by
    calc (r₁₂ ≫ p₂ (p' ≫ g)) ≫ p' ≫ g = (r₂₃ ≫ p₁ (p' ≫ g) ≫ p') ≫ g := by rw [← h₁₂]; simp
      _ = r₂₃ ≫ p₁ (p' ≫ g) ≫ (p' ≫ g) := by simp
      _ = r₂₃ ≫ p₂ (p' ≫ g) ≫ (p' ≫ g) := by rw [pullback.condition]
      _ = _ := by simp
  let m : W ⟶ R (p' ≫ g) := pullback.lift (r₁₂ ≫ p₂ (p' ≫ g)) (r₂₃ ≫ p₂ (p' ≫ g)) hm
  have hj : pullback.lift (w ≫ D.V.obj.hom) (r₂₃ ≫ p₁ (p' ≫ g)) (by simpa only [Category.assoc] using hy) ≫
      jRc p' g ≫ p₂ (p' ≫ g) = r₂₃ ≫ p₁ (p' ≫ g) := by simp
  have C1 := D.actCocycle w (pullback.lift (w ≫ D.V.obj.hom) (r₂₃ ≫ p₁ (p' ≫ g))
      (by simpa only [Category.assoc] using hy) ≫ jRc p' g) r₂₃ m (by simp) (by rw [act_hom, Category.assoc, hj])
    (by rw [hw]; simp [m]) (by simp [m])
  have C2 : act D.V.obj D.θ.hom w m (by rw [hw]; simp [m]) =
      act D.V.obj D.θ.hom (z ≫ aM α) r₁₃ (by simp [z, h₁₃]) :=
    D.actCocycle (z ≫ aM α) r₁₂ m r₁₃ (by simp [z]) _ _ (by simp [m, h₁₃'])
  rw [θUpt_of_eq α (θUpt α c r₁₂ hc) r₂₃ _ _ hF, C1, C2, θUpt_of_eq α c r₁₃ _ (z ≫ aM α) (by
    congr 1; apply pullback.hom_ext <;> simp [z, h₁₃])]

lemma kRc_eq₁ {W : Scheme.{u}} {r r' : W ⟶ R (p' ≫ g)} (e : r ≫ kRc p' g = r' ≫ kRc p' g) :
    r ≫ p₁ (p' ≫ g) ≫ p' = r' ≫ p₁ (p' ≫ g) ≫ p' := by
  have := congrArg (· ≫ p₁ g) e; simpa using this

lemma kRc_eq₂ {W : Scheme.{u}} {r r' : W ⟶ R (p' ≫ g)} (e : r ≫ kRc p' g = r' ≫ kRc p' g) :
    r ≫ p₂ (p' ≫ g) ≫ p' = r' ≫ p₂ (p' ≫ g) ≫ p' := by
  have := congrArg (· ≫ p₂ g) e; simpa using this

/-- **Independence of the lift**: the candidate map only depends on the image of `r` in `R g`. -/
lemma θUpt_indep {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (r r' : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p') (e : r ≫ kRc p' g = r' ≫ kRc p' g) :
    θUpt α c r hc = θUpt α c r' (by rw [hc, kRc_eq₁ e]) := by
  have e₁ := kRc_eq₁ e
  have e₂ := kRc_eq₂ e
  let r0 : W ⟶ R (p' ≫ g) := pullback.lift (r ≫ p₁ (p' ≫ g)) (r' ≫ p₁ (p' ≫ g)) (by
    simpa using congrArg (· ≫ g) e₁)
  let r1 : W ⟶ R (p' ≫ g) := pullback.lift (r ≫ p₁ (p' ≫ g)) (r' ≫ p₂ (p' ≫ g)) (by
    rw [Category.assoc, pullback.condition]
    simpa using congrArg (· ≫ g) e₂)
  let r2 : W ⟶ R (p' ≫ g) := pullback.lift (r ≫ p₂ (p' ≫ g)) (r' ≫ p₂ (p' ≫ g)) (by
    simpa using congrArg (· ≫ g) e₂)
  have A : θUpt α c r0 (by simp [r0, hc]) = c := θUpt_diag α c r0 _ (by simp [r0, e₁])
  have B := θUpt_cocycle α c r0 r' r1 (by simp [r0, hc]) (by simp [r0]) (by simp [r0, r1]) (by simp [r1])
  have Cc := θUpt_cocycle α c r r2 r1 hc (by simp [r2]) (by simp [r1]) (by simp [r1, r2])
  have Dd := θUpt_diag α (θUpt α c r hc) r2 (by rw [θUpt_hom]; simp [r2]) (by simp [r2, e₂])
  exact Dd.symm.trans (Cc.trans (B.symm.trans (θUpt_congr α A rfl)))

@[reassoc]
lemma lift_bM_fst_aM {W : Scheme.{u}} (w : W ⟶ D.V.obj.left) (y : W ⟶ X') (hy : w ≫ D.V.obj.hom = y) :
    pullback.lift (w ≫ bM α ≫ pullback.fst _ _) y (by
        rw [Category.assoc, Category.assoc, pullback.condition, bM_snd_assoc, reassoc_of% hy]) ≫ aM α = w := by
  have : pullback.lift (w ≫ bM α ≫ pullback.fst _ _) y (by
      rw [Category.assoc, Category.assoc, pullback.condition, bM_snd_assoc, reassoc_of% hy]) = w ≫ bM α := by
    apply pullback.hom_ext
    · simp
    · simp [hy]
  rw [this, Category.assoc, bM_aM, Category.comp_id]

variable [IsFinite p'] [Surjective p']

/-- **The descended gluing map** `p₁^* U' ⟶ U'` over `R g`. -/
lemma exists_θU : ∃ φ : pullback U'.obj.hom (p₁ g) ⟶ U'.obj.left,
    φ ≫ U'.obj.hom = pullback.snd U'.obj.hom (p₁ g) ≫ p₂ g ∧
    ∀ {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (ρ : W ⟶ R g) (r : W ⟶ R (p' ≫ g))
      (hc : c ≫ U'.obj.hom = ρ ≫ p₁ g) (hr : r ≫ kRc p' g = ρ),
      pullback.lift c ρ hc ≫ φ = θUpt α c r (by rw [hc, ← hr, Category.assoc, uR_p₁]) := by
  let qA := pullback.fst (pullback.snd U'.obj.hom (p₁ g)) (kRc p' g)
  let sA := pullback.snd (pullback.snd U'.obj.hom (p₁ g)) (kRc p' g)
  have hqs : qA ≫ pullback.snd U'.obj.hom (p₁ g) = sA ≫ kRc p' g := pullback.condition
  have : IsFinite qA := MorphismProperty.pullback_fst (P := @IsFinite) _ _ inferInstance
  have : Surjective qA := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  have hA : (qA ≫ pullback.fst U'.obj.hom (p₁ g)) ≫ U'.obj.hom = sA ≫ p₁ (p' ≫ g) ≫ p' := by
    rw [Category.assoc, pullback.condition, reassoc_of% hqs, uR_p₁]
  let hU := θUpt α (qA ≫ pullback.fst _ _) sA hA
  have hkk := pullback.condition (f := qA) (g := qA)
  obtain ⟨φ, hφb, hφq⟩ := descend_map qA U'.obj.hom (pullback.snd U'.obj.hom (p₁ g) ≫ p₂ g) hU
    (by rw [θUpt_hom, reassoc_of% hqs, uR_p₂])
    (by
      rw [comp_θUpt, comp_θUpt]
      refine (θUpt_congr α (by rw [reassoc_of% hkk]) rfl).trans ?_
      exact θUpt_indep α _ _ _ _ (by simp only [Category.assoc, ← hqs]; rw [reassoc_of% hkk]))
  refine ⟨φ, hφb, fun {W} c ρ r hc hr => ?_⟩
  have hl : pullback.lift c ρ hc = pullback.lift (pullback.lift c ρ hc) r (by simp [hr]) ≫ qA := by simp [qA]
  rw [hl, Category.assoc, hφq, comp_θUpt]
  exact θUpt_congr α (by simp [qA]) (by simp [sA])

/-- The descended gluing map, on underlying schemes. -/
noncomputable def θUleft : pullback U'.obj.hom (p₁ g) ⟶ U'.obj.left := (exists_θU α).choose

@[reassoc (attr := simp)]
lemma θUleft_hom : θUleft α ≫ U'.obj.hom = pullback.snd U'.obj.hom (p₁ g) ≫ p₂ g :=
  (exists_θU α).choose_spec.1

lemma lift_θUleft {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (ρ : W ⟶ R g) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = ρ ≫ p₁ g) (hr : r ≫ kRc p' g = ρ) :
    pullback.lift c ρ hc ≫ θUleft α = θUpt α c r (by rw [hc, ← hr, Category.assoc, uR_p₁]) :=
  (exists_θU α).choose_spec.2 c ρ r hc hr

/-- **The descended gluing map** `p₁^* U' ⟶ p₂^* U'` over `R g`. -/
noncomputable def θUhom : (pb (p₁ g)).obj U'.obj ⟶ (pb (p₂ g)).obj U'.obj :=
  Over.homMk (pullback.lift (θUleft α) (pullback.snd U'.obj.hom (p₁ g)) (θUleft_hom α)) (by simp)

/-- **The action of the descended gluing map**, through any lift `r` to `R (p' ≫ g)`. -/
lemma act_θU {W : Scheme.{u}} (c : W ⟶ U'.obj.left) (ρ : W ⟶ R g) (r : W ⟶ R (p' ≫ g))
    (hc : c ≫ U'.obj.hom = ρ ≫ p₁ g) (hr : r ≫ kRc p' g = ρ) :
    act U'.obj (θUhom α) c ρ hc = θUpt α c r (by rw [hc, ← hr, Category.assoc, uR_p₁]) := by
  rw [← lift_θUleft α c ρ r hc hr]
  simp only [act, θUhom, Over.homMk_left, pullback.lift_fst]

lemma θU_actDiag : ActDiag U'.obj (θUhom α) := by
  intro W c ρ hc hρ
  subst hρ
  let π := pullback.fst (c ≫ U'.obj.hom ≫ Δ g) (kRc p' g)
  let r := pullback.snd (c ≫ U'.obj.hom ≫ Δ g) (kRc p' g)
  have e : r ≫ kRc p' g = π ≫ c ≫ U'.obj.hom ≫ Δ g := pullback.condition.symm
  have : Surjective π := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  refine eq_of_comp_eq_of_surjective U'.obj.hom (c ≫ U'.obj.hom) _ _ (by rw [act_hom]; simp) rfl π ?_
  rw [comp_act, act_θU α _ _ r _ e]
  refine θUpt_diag α _ _ _ ?_
  have e1 := congrArg (· ≫ p₁ g) e
  have e2 := congrArg (· ≫ p₂ g) e
  simp only [Category.assoc, uR_p₁, uR_p₂, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id] at e1 e2
  rw [e1, e2]

lemma θU_actCocycle : ActCocycle U'.obj (θUhom α) := by
  intro W c ρ₁₂ ρ₂₃ ρ₁₃ h h' h'' h₃
  have h12 : ρ₁₂ ≫ p₂ g = ρ₂₃ ≫ p₁ g := by rw [← h', act_hom]
  have h13 : ρ₁₃ ≫ p₁ g = ρ₁₂ ≫ p₁ g := by rw [← h'', h]
  let π₁ := pullback.fst ρ₁₂ (kRc p' g)
  let r₁ := pullback.snd ρ₁₂ (kRc p' g)
  let π₂ := pullback.fst (π₁ ≫ ρ₂₃) (kRc p' g)
  let r₂₃ := pullback.snd (π₁ ≫ ρ₂₃) (kRc p' g)
  let π := π₂ ≫ π₁
  let r₁₂ := π₂ ≫ r₁
  have e1 : r₁ ≫ kRc p' g = π₁ ≫ ρ₁₂ := pullback.condition.symm
  have e12 : r₁₂ ≫ kRc p' g = π ≫ ρ₁₂ := by simp only [r₁₂, π, Category.assoc, e1]
  have e23 : r₂₃ ≫ kRc p' g = π ≫ ρ₂₃ := by
    simp only [r₂₃, π, Category.assoc]; exact pullback.condition.symm
  have f1 : r₁₂ ≫ p₁ (p' ≫ g) ≫ p' = π ≫ ρ₁₃ ≫ p₁ g := by
    rw [h13]; simpa using congrArg (· ≫ p₁ g) e12
  have f2 : r₁₂ ≫ p₂ (p' ≫ g) ≫ p' = π ≫ ρ₁₂ ≫ p₂ g := by
    simpa using congrArg (· ≫ p₂ g) e12
  have f2' : r₂₃ ≫ p₁ (p' ≫ g) ≫ p' = π ≫ ρ₂₃ ≫ p₁ g := by
    simpa using congrArg (· ≫ p₁ g) e23
  have f3 : r₂₃ ≫ p₂ (p' ≫ g) ≫ p' = π ≫ ρ₁₃ ≫ p₂ g := by
    rw [h₃]; simpa using congrArg (· ≫ p₂ g) e23
  let r₁₃ : _ ⟶ R (p' ≫ g) := pullback.lift (r₁₂ ≫ p₁ (p' ≫ g)) (r₂₃ ≫ p₂ (p' ≫ g)) (by
    calc (r₁₂ ≫ p₁ (p' ≫ g)) ≫ p' ≫ g = (r₁₂ ≫ p₁ (p' ≫ g) ≫ p') ≫ g := by simp
      _ = (π ≫ ρ₁₃ ≫ p₁ g) ≫ g := by rw [f1]
      _ = π ≫ ρ₁₃ ≫ p₁ g ≫ g := by simp
      _ = π ≫ ρ₁₃ ≫ p₂ g ≫ g := by rw [pullback.condition]
      _ = (r₂₃ ≫ p₂ (p' ≫ g) ≫ p') ≫ g := by rw [f3]; simp
      _ = _ := by simp)
  have e13 : r₁₃ ≫ kRc p' g = π ≫ ρ₁₃ := by
    apply pullback.hom_ext
    · rw [Category.assoc, uR_p₁, Category.assoc, ← f1]; simp [r₁₃]
    · rw [Category.assoc, uR_p₂, Category.assoc, ← f3]; simp [r₁₃]
  have : Surjective π₁ := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  have : Surjective π₂ := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  have : Surjective π := inferInstanceAs (Surjective (π₂ ≫ π₁))
  refine eq_of_comp_eq_of_surjective U'.obj.hom (ρ₁₃ ≫ p₂ g) _ _ (by rw [act_hom, h₃]) (act_hom _ _ _ _ _) π ?_
  have hc : (π ≫ c) ≫ U'.obj.hom = r₁₂ ≫ p₁ (p' ≫ g) ≫ p' := by
    rw [f1, Category.assoc, h, h13]
  have A : π ≫ act U'.obj (θUhom α) c ρ₁₂ h = θUpt α (π ≫ c) r₁₂ hc := by
    rw [comp_act, act_θU α _ _ r₁₂ _ e12]
  rw [comp_act, act_congr _ _ A rfl, act_θU α _ _ r₂₃ _ e23, comp_act U'.obj (θUhom α) π c ρ₁₃ h'', act_θU α _ _ r₁₃ _ e13]
  exact θUpt_cocycle α (π ≫ c) r₁₂ r₂₃ r₁₃ hc (by rw [f2, f2', h12]) (by simp [r₁₃]) (by simp [r₁₃])

/-- **The descended datum** for `g`. -/
noncomputable def descDatum : Datum g where
  V := U'
  θ := isoOfAct (θU_actDiag α) (θU_actCocycle α)
  diag := diag_of_actDiag (θU_actDiag α)
  cocycle := cocycle_of_actCocycle (θU_actCocycle α)

@[simp] lemma descDatum_V : (descDatum α).V = U' := rfl
@[simp] lemma descDatum_θ_hom : (descDatum α).θ.hom = θUhom α := rfl

section final

variable {U : FiniteEtaleOver S} (γ : can g U ≅ descDatum α)

/-- The identification of the finite étale object `(p' ≫ g)^* U ≅ V` over `X'`. -/
noncomputable def eV : (pullFE (p' ≫ g)).obj U ≅ D.V :=
  (finEt X').isoMk (X := (pullFE (p' ≫ g)).obj U) (Y := (pullFE p').obj ((pullFE g).obj U))
    (cmp p' g (p' ≫ g) rfl U.obj).symm ≪≫ (pullFE p').mapIso (Datum.isoV γ) ≪≫
    Datum.isoV α ≪≫
    ObjectProperty.isoMk _ (Over.isoMk (asIso (pullback.fst D.V.obj.hom (𝟙 X'))) (by
      rw [asIso_hom, pullback.condition, Category.comp_id]; rfl))

/-- The map `g^* U ⟶ U'` underlying `γ`. -/
noncomputable abbrev γM : pullback U.obj.hom g ⟶ U'.obj.left := (γ.hom : Datum.Hom _ _).f.hom.left

@[reassoc (attr := simp)]
lemma γM_hom : γM α γ ≫ U'.obj.hom = pullback.snd U.obj.hom g := Over.w (γ.hom : Datum.Hom _ _).f.hom

lemma eV_left {W : Scheme.{u}} (v : W ⟶ pullback U.obj.hom (p' ≫ g)) :
    v ≫ (eV α γ).hom.hom.left =
      pullback.lift (pullback.lift (f := U.obj.hom) (g := g) (v ≫ pullback.fst _ _) (v ≫ pullback.snd _ _ ≫ p')
        (by simp [pullback.condition]) ≫ γM α γ) (v ≫ pullback.snd _ _) (by simp [γM_hom]) ≫ aM α := by
  let φ : (pb g).obj U.obj ⟶ U'.obj := (γ.hom : Datum.Hom _ _).f.hom
  have c1 : (cmp p' g (p' ≫ g) rfl U.obj).inv.left ≫ pullback.fst (pullback.snd U.obj.hom g) p' =
      pullback.lift (f := U.obj.hom) (g := g) (pullback.fst _ _) (pullback.snd _ _ ≫ p')
        (by simp [pullback.condition]) := cmp_inv_left_fst _ _ _ _ _
  have c2 : (cmp p' g (p' ≫ g) rfl U.obj).inv.left ≫ pullback.snd (pullback.snd U.obj.hom g) p' =
      pullback.snd U.obj.hom (p' ≫ g) := cmp_inv_left_snd _ _ _ _ _
  have key : v ≫ (cmp p' g (p' ≫ g) rfl U.obj).inv.left ≫ ((pb p').map φ).left =
      pullback.lift (pullback.lift (f := U.obj.hom) (g := g) (v ≫ pullback.fst _ _) (v ≫ pullback.snd _ _ ≫ p')
        (by simp [pullback.condition]) ≫ γM α γ) (v ≫ pullback.snd _ _) (by simp [γM_hom]) := by
    refine pullback.hom_ext (f := U'.obj.hom) (g := p') ?_ ?_
    · simp only [pb_map_left, pb_obj_hom, pullback.lift_fst, Category.assoc]
      rw [reassoc_of% c1, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp
    · simp only [pb_map_left, pb_obj_hom, pullback.lift_snd, Category.assoc]
      rw [c2]
  change v ≫ (cmp p' g (p' ≫ g) rfl U.obj).inv.left ≫ ((pb p').map φ).left ≫
    (α.hom : Datum.Hom _ _).f.hom.left ≫ pullback.fst D.V.obj.hom (𝟙 X') = _
  unfold aM
  rw [reassoc_of% key]

/-- **Compatibility of `eV` with the gluing maps.** -/
lemma eV_comm : (pb (p₁ (p' ≫ g))).map (eV α γ).hom.hom ≫ D.θ.hom =
    (canIso (p' ≫ g) U.obj).hom ≫ (pb (p₂ (p' ≫ g))).map (eV α γ).hom.hom := by
  refine (comm_iff_act ((pb (p' ≫ g)).obj U.obj) (canIso (p' ≫ g) U.obj).hom D.θ.hom (eV α γ).hom.hom).2
    (fun {W} v r h => ?_)
  have h' : v ≫ pullback.snd U.obj.hom (p' ≫ g) = r ≫ p₁ (p' ≫ g) := h
  let y : W ⟶ pullback U.obj.hom g := pullback.lift (f := U.obj.hom) (g := g) (v ≫ pullback.fst _ _)
    (v ≫ pullback.snd _ _ ≫ p') (by simp [pullback.condition])
  have hy : y ≫ pullback.snd U.obj.hom g = (r ≫ kRc p' g) ≫ p₁ g := by
    simp [y, reassoc_of% h']
  have G := Datum.Hom.act_comm γ.hom y (r ≫ kRc p' g) hy
  change act U'.obj (θUhom α) (y ≫ γM α γ) (r ≫ kRc p' g) _ =
    act ((pb g).obj U.obj) (canIso g U.obj).hom y (r ≫ kRc p' g) hy ≫ γM α γ at G
  rw [act_can, act_θU α _ _ r _ rfl] at G
  let c₁ := y ≫ γM α γ
  have hc₁ : c₁ ≫ U'.obj.hom = r ≫ p₁ (p' ≫ g) ≫ p' := by simp [c₁, y, reassoc_of% h']
  let w := act D.V.obj D.θ.hom (pullback.lift c₁ (r ≫ p₁ (p' ≫ g)) (by rw [hc₁, Category.assoc]) ≫ aM α) r
    (by simp)
  have G' : pullback.lift (f := U.obj.hom) (g := g) (v ≫ pullback.fst _ _) (r ≫ p₂ (p' ≫ g) ≫ p')
      (by
        have h1 := pullback.condition (f := U.obj.hom) (g := p' ≫ g)
        have hq := pullback.condition (f := p' ≫ g) (g := p' ≫ g)
        simp only [Category.assoc] at h1 hq ⊢
        rw [h1, reassoc_of% h', hq]) ≫ γM α γ = w ≫ bM α ≫ pullback.fst _ _ := by
    refine Eq.trans ?_ G.symm
    congr 1
    apply pullback.hom_ext <;> simp [y]
  refine Eq.trans (act_congr _ _ (eV_left α γ v) rfl) ?_
  rw [act_can]
  refine Eq.trans ?_ (eV_left α γ _).symm
  have L : act D.V.obj D.θ.hom (pullback.lift (f := U'.obj.hom) (g := p') c₁ (v ≫ pullback.snd _ _)
      (by simp [c₁, y]) ≫ aM α) r (by simp [h']) = w :=
    act_congr _ _ (by congr 1; apply pullback.hom_ext <;> simp [h']) rfl
  refine L.trans ((lift_bM_fst_aM α w (r ≫ p₂ (p' ≫ g)) (act_hom _ _ _ _ _)).symm.trans ?_)
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst, ← G']
    congr 1
    apply pullback.hom_ext <;> simp
  · simp

end final

end comp

/-- **Lemma Comp (transitivity of effective descent).** If every finite étale descent datum along the finite
surjective `p'` and along `g` is effective, then so is every datum along `p' ≫ g`. -/
theorem essSurj_comp_of_essSurj {X' S' S : Scheme.{u}} (p' : X' ⟶ S') (g : S' ⟶ S)
    [IsFinite p'] [Surjective p'] [(finiteEtaleToDescent p').EssSurj] [(finiteEtaleToDescent g).EssSurj] :
    (finiteEtaleToDescent (p' ≫ g)).EssSurj where
  mem_essImage D := by
    let D' := (pullDatum (𝟙 X') g (sqId p' g)).obj D
    let U' := (finiteEtaleToDescent p').objPreimage D'
    let α : can p' U' ≅ D' := (finiteEtaleToDescent p').objObjPreimageIso D'
    let E := descDatum α
    let U := (finiteEtaleToDescent g).objPreimage E
    let γ : can g U ≅ E := (finiteEtaleToDescent g).objObjPreimageIso E
    exact ⟨U, ⟨Datum.isoMk (eV α γ) (eV_comm α γ)⟩⟩


end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
