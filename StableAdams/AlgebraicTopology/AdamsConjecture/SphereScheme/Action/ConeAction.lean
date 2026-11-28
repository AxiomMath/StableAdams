module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.BlockSum
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Coherence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedD
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group actions on interval cones and on `D^n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

section generic

variable {B U V G : Scheme.{0}} (pU : U ⟶ B) (pV : V ⟶ B) (f : U ⟶ V) (pG : G ⟶ B)
  (aU : pullback pU pG ⟶ U) (aV : pullback pV pG ⟶ V) (s : SimplexCategory)

@[reassoc] lemma coneStr_inl : coprod.inl ≫ coneStrApp pU pV s = 𝟙 B := coprod.inl_desc _ _

@[reassoc] lemma coneStr_V : coprod.inl ≫ coprod.inr ≫ coneStrApp pU pV s = pV := by
  rw [coneStrApp, coprod.inr_desc, coprod.inl_desc]

@[reassoc] lemma coneStr_U (a : Mixed s) :
    Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr ≫ coneStrApp pU pV s = pU := by
  rw [coneStrApp, coprod.inr_desc, coprod.inr_desc, Sigma.ι_desc]

/-- The action on the `V ⨿ ∐ U` part, first-coordinate-in-`V`. -/
noncomputable def coneActV :
    pullback (coprod.inl ≫ coprod.inr ≫ coneStrApp pU pV s) pG ⟶ coneObj B U V s :=
  pbT (coneStr_V pU pV s) rfl ≫ aV ≫ coprod.inl ≫ coprod.inr

/-- The action on a `U` summand of label `a`. -/
noncomputable def coneActU (a : Mixed s) :
    pullback (Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr ≫ coneStrApp pU pV s)
      pG ⟶ coneObj B U V s :=
  pbT (coneStr_U pU pV s a) rfl ≫ aU ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr

/-- The action on the complement `V ⨿ ∐ U`. -/
noncomputable def coneActC : pullback (coprod.inr ≫ coneStrApp pU pV s) pG ⟶ coneObj B U V s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coprod.inr ≫ coneStrApp pU pV s) pG)
    (coneActV pU pV pG aV s)
    (sigmaDescL (coprod.inr ≫ coprod.inr ≫ coneStrApp pU pV s) pG
      (coneActU pU pV pG aU s))).1

/-- The degree-`s` action `C(f)_s ×_B G ⟶ C(f)_s`: identity on the basepoint summand, `aV` on
`V` and `aU` on each `U` summand. -/
noncomputable def coneAct : pullback (coneStrApp pU pV s) pG ⟶ coneObj B U V s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneStrApp pU pV s) pG)
    (pbT (coneStr_inl pU pV s) rfl ≫ pullback.fst _ _ ≫ coprod.inl)
    (coneActC pU pV pG aU aV s)).1

lemma pbL₁_coneAct : pbL₁ (coneStrApp pU pV s) pG ≫ coneAct pU pV pG aU aV s =
    pbT (coneStr_inl pU pV s) rfl ≫ pullback.fst _ _ ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneStrApp pU pV s) pG) _ _).2.1

lemma pbL₂_coneAct : pbL₂ (coneStrApp pU pV s) pG ≫ coneAct pU pV pG aU aV s =
    coneActC pU pV pG aU aV s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneStrApp pU pV s) pG) _ _).2.2

lemma pbL₁_coneActC : pbL₁ (coprod.inr ≫ coneStrApp pU pV s) pG ≫ coneActC pU pV pG aU aV s =
    coneActV pU pV pG aV s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coprod.inr ≫ coneStrApp pU pV s) pG) _ _).2.1

lemma pbL₂_coneActC : pbL₂ (coprod.inr ≫ coneStrApp pU pV s) pG ≫ coneActC pU pV pG aU aV s =
    sigmaDescL (coprod.inr ≫ coprod.inr ≫ coneStrApp pU pV s) pG (coneActU pU pV pG aU s) :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coprod.inr ≫ coneStrApp pU pV s) pG) _ _).2.2

variable {T : Scheme.{0}}

@[reassoc] lemma coneAct_base (b : T ⟶ B) (g : T ⟶ G) (h : b = g ≫ pG) :
    pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, coneStr_inl, Category.comp_id, h]) ≫
      coneAct pU pV pG aU aV s = b ≫ coprod.inl := by
  have e : pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, coneStr_inl,
      Category.comp_id, h]) = pullback.lift (f := coprod.inl ≫ coneStrApp pU pV s) (g := pG) b g
        (by rw [coneStr_inl, Category.comp_id, h]) ≫ pbL₁ (coneStrApp pU pV s) pG := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, pbL₁_coneAct]
  pb_simp

@[reassoc] lemma coneAct_V (x : T ⟶ V) (g : T ⟶ G) (h : x ≫ pV = g ≫ pG) :
    pullback.lift (x ≫ coprod.inl ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneStr_V, h]) ≫ coneAct pU pV pG aU aV s =
      pullback.lift x g h ≫ aV ≫ coprod.inl ≫ coprod.inr := by
  have e : pullback.lift (x ≫ coprod.inl ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneStr_V, h]) =
      pullback.lift (f := coprod.inl ≫ coprod.inr ≫ coneStrApp pU pV s) (g := pG) x g
        (by rw [coneStr_V, h]) ≫ pbL₁ (coprod.inr ≫ coneStrApp pU pV s) pG ≫
          pbL₂ (coneStrApp pU pV s) pG := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, pbL₂_coneAct, pbL₁_coneActC, coneActV, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

@[reassoc] lemma coneAct_U (a : Mixed s) (x : T ⟶ U) (g : T ⟶ G) (h : x ≫ pU = g ≫ pG) :
    pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, Category.assoc, coneStr_U, h]) ≫
        coneAct pU pV pG aU aV s =
      pullback.lift x g h ≫ aU ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr := by
  have e : pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, Category.assoc, coneStr_U, h]) =
      pullback.lift (f := Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr ≫
          coneStrApp pU pV s) (g := pG) x g (by rw [coneStr_U, h]) ≫
        sigmaPieceL (coprod.inr ≫ coprod.inr ≫ coneStrApp pU pV s) pG a ≫
        pbL₂ (coprod.inr ≫ coneStrApp pU pV s) pG ≫ pbL₂ (coneStrApp pU pV s) pG := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, Category.assoc, pbL₂_coneAct, pbL₂_coneActC,
    sigmaPieceL_descL, coneActU, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

variable {s}

/-- Points of `C(f)_s` lie in the basepoint summand, `V`, or a `U` summand. -/
lemma cone_pure_ext {W : Scheme.{0}} (c : T ⟶ coneObj B U V s) {u w : T ⟶ W}
    (h₀ : ∀ {P : Scheme.{0}} (q : P ⟶ T) (b : P ⟶ B), q ≫ c = b ≫ coprod.inl → q ≫ u = q ≫ w)
    (hV : ∀ {P : Scheme.{0}} (q : P ⟶ T) (x : P ⟶ V), q ≫ c = x ≫ coprod.inl ≫ coprod.inr →
      q ≫ u = q ≫ w)
    (hU : ∀ {P : Scheme.{0}} (q : P ⟶ T) (a : Mixed s) (x : P ⟶ U),
      q ≫ c = x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr → q ≫ u = q ≫ w) :
    u = w := by
  refine hom_ext_coprod c (fun q b hb => h₀ q b hb) (fun q y hy => ?_)
  refine hom_ext_coprod y (fun q' x hx => ?_) (fun q' z hz => ?_)
  · have key : (q' ≫ q) ≫ c = x ≫ coprod.inl ≫ coprod.inr := by
      simp only [Category.assoc]; rw [hy, reassoc_of% hx]
    simpa only [Category.assoc] using hV (q' ≫ q) x key
  · refine hom_ext_sigma z (fun a P r x hx => ?_)
    have key : (r ≫ q' ≫ q) ≫ c =
        x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr := by
      simp only [Category.assoc]; rw [hy, reassoc_of% hz, reassoc_of% hx]
    simpa only [Category.assoc] using hU (r ≫ q' ≫ q) a x key

variable (hf : f ≫ pV = pU) (haU : aU ≫ pU = pullback.fst _ _ ≫ pU)
  (hfa : pullback.map pU pG pV pG f (𝟙 G) (𝟙 B) (by rw [Category.comp_id, hf])
    (by rw [Category.comp_id, Category.id_comp]) ≫ aV = aU ≫ f)

include hf haU hfa in
/-- The action on a `U`-point placed by an arbitrary label. -/
lemma coneAct_lab {r : SimplexCategory} (c : r ⟶ ⦋1⦌) (x : T ⟶ U) (g : T ⟶ G)
    (h : x ≫ pU = g ≫ pG) :
    pullback.lift (x ≫ coneLabelMap pU f c) g (by
        rw [Category.assoc, coneLabelMap_str pU pV f hf, h]) ≫ coneAct pU pV pG aU aV r =
      pullback.lift x g h ≫ aU ≫ coneLabelMap pU f c := by
  classical
  by_cases h0 : IsConst0 c
  · have e : x ≫ coneLabelMap pU f c = (x ≫ pU) ≫ coprod.inl := by
      unfold coneLabelMap; rw [dite_eq_left h0, Category.assoc]
    rw [liftEq e rfl, coneAct_base _ _ _ _ _ _ _ _ h]
    unfold coneLabelMap; rw [dite_eq_left h0, reassoc_of% haU]
    simp only [pullback.lift_fst_assoc, Category.assoc]
  by_cases h1 : IsConst1 c
  · have e : x ≫ coneLabelMap pU f c = (x ≫ f) ≫ coprod.inl ≫ coprod.inr := by
      unfold coneLabelMap; rw [dite_eq_right h0, dite_eq_left h1, Category.assoc]
    rw [liftEq e rfl, coneAct_V _ _ _ _ _ _ _ _ (by rw [Category.assoc, hf, h])]
    have hm : pullback.lift x g h ≫ pullback.map pU pG pV pG f (𝟙 G) (𝟙 B)
        (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, Category.id_comp]) =
        pullback.lift (x ≫ f) g (by rw [Category.assoc, hf, h]) := by
      apply pullback.hom_ext <;> pb_simp
    unfold coneLabelMap; rw [dite_eq_right h0, dite_eq_left h1, ← reassoc_of% hfa, reassoc_of% hm]
  · have e : x ≫ coneLabelMap pU f c =
        x ≫ Sigma.ι (fun _ : Mixed r => U) ⟨c, h0, h1⟩ ≫ coprod.inr ≫ coprod.inr := by
      unfold coneLabelMap; rw [dite_eq_right h0, dite_eq_right h1]
    rw [liftEq e rfl, coneAct_U _ _ _ _ _ _ _ _ _ h]
    unfold coneLabelMap; rw [dite_eq_right h0, dite_eq_right h1]

omit hf haU hfa in
@[reassoc] lemma lift_pbMap {X Y Z X' Y' Z' : Scheme.{0}} {f₁ : X ⟶ Z} {g₁ : Y ⟶ Z} {f₂ : X' ⟶ Z'}
    {g₂ : Y' ⟶ Z'} (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f₁ ≫ i₃ = i₁ ≫ f₂)
    (e₂ : g₁ ≫ i₃ = i₂ ≫ g₂) (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ f₁ = b ≫ g₁) :
    pullback.lift a b h ≫ pullback.map f₁ g₁ f₂ g₂ i₁ i₂ i₃ e₁ e₂ =
      pullback.lift (a ≫ i₁) (b ≫ i₂) (by rw [Category.assoc, ← e₁, ← Category.assoc, h,
        Category.assoc, e₂, Category.assoc]) := by
  apply pullback.hom_ext <;> pb_simp

omit hf haU hfa in
/-- Maps out of `C(f)_s ×_B G` are determined on the three kinds of points. -/
lemma coneAct_pb_ext {W : Scheme.{0}} {u w : pullback (coneStrApp pU pV s) pG ⟶ W}
    (h₀ : ∀ {T : Scheme.{0}} (b : T ⟶ B) (g : T ⟶ G) (h : b = g ≫ pG),
      pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, coneStr_inl, Category.comp_id, h])
        ≫ u = pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, coneStr_inl,
          Category.comp_id, h]) ≫ w)
    (hV : ∀ {T : Scheme.{0}} (x : T ⟶ V) (g : T ⟶ G) (h : x ≫ pV = g ≫ pG),
      pullback.lift (x ≫ coprod.inl ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneStr_V, h]) ≫ u =
      pullback.lift (x ≫ coprod.inl ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneStr_V, h]) ≫ w)
    (hU : ∀ {T : Scheme.{0}} (a : Mixed s) (x : T ⟶ U) (g : T ⟶ G) (h : x ≫ pU = g ≫ pG),
      pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, Category.assoc, coneStr_U, h]) ≫ u =
      pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, Category.assoc, coneStr_U, h]) ≫ w) : u = w := by
  apply cone_pure_ext (pullback.fst (coneStrApp pU pV s) pG)
  · intro P q b hb
    have hc := q ≫= pullback.condition (f := coneStrApp pU pV s) (g := pG)
    rw [reassoc_of% hb, coneStr_inl, Category.comp_id] at hc
    rw [pt_eq_lift q, liftEq hb rfl]
    exact h₀ b _ (by simpa only [Category.assoc] using hc)
  · intro P q x hx
    have hc := q ≫= pullback.condition (f := coneStrApp pU pV s) (g := pG)
    rw [reassoc_of% hx, coneStr_V] at hc
    rw [pt_eq_lift q, liftEq hx rfl]
    exact hV x _ (by simpa only [Category.assoc] using hc)
  · intro P q a x hx
    have hc := q ≫= pullback.condition (f := coneStrApp pU pV s) (g := pG)
    rw [reassoc_of% hx, coneStr_U] at hc
    rw [pt_eq_lift q, liftEq hx rfl]
    exact hU a x _ (by simpa only [Category.assoc] using hc)

include hf haU hfa in
/-- Simplicial naturality of the cone action. -/
theorem coneAct_natural {r : SimplexCategory} (α : r ⟶ s) :
    pullback.map _ _ _ _ (coneMap pU f α) (𝟙 G) (𝟙 B)
        (by rw [Category.comp_id, coneMap_coneStrApp pU pV f hf])
        (by rw [Category.comp_id, Category.id_comp]) ≫ coneAct pU pV pG aU aV r =
      coneAct pU pV pG aU aV s ≫ coneMap pU f α := by
  apply coneAct_pb_ext
  · intro T b g h
    rw [lift_pbMap_assoc, liftEq (show (b ≫ coprod.inl) ≫ coneMap pU f α = b ≫ coprod.inl by
      rw [Category.assoc, inl_coneMap]) (Category.comp_id _), coneAct_base _ _ _ _ _ _ _ _ h,
      coneAct_base_assoc _ _ _ _ _ _ _ _ h, inl_coneMap]
  · intro T x g h
    rw [lift_pbMap_assoc, liftEq (show (x ≫ coprod.inl ≫ coprod.inr) ≫ coneMap pU f α =
      x ≫ coprod.inl ≫ coprod.inr by simp only [Category.assoc, inr_inl_coneMap])
      (Category.comp_id _), coneAct_V _ _ _ _ _ _ _ _ h, coneAct_V_assoc _ _ _ _ _ _ _ _ h,
      inr_inl_coneMap]
  · intro T a x g h
    rw [lift_pbMap_assoc, liftEq (show (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫
      coprod.inr) ≫ coneMap pU f α = x ≫ coneLabelMap pU f (α ≫ a.1) by
        simp only [Category.assoc, ι_inr_inr_coneMap]) (Category.comp_id _),
      coneAct_lab _ _ _ _ _ _ hf haU hfa _ x g h, coneAct_U_assoc _ _ _ _ _ _ _ _ _ h,
      ι_inr_inr_coneMap]

omit hf haU hfa in
/-- The action lies over the structure map and fixes the basepoint summand. -/
theorem coneAct_str (haV : aV ≫ pV = pullback.fst _ _ ≫ pV) (haU : aU ≫ pU = pullback.fst _ _ ≫ pU) :
    coneAct pU pV pG aU aV s ≫ coneStrApp pU pV s = pullback.fst _ _ ≫ coneStrApp pU pV s := by
  apply coneAct_pb_ext
  · intro T b g h
    rw [coneAct_base_assoc _ _ _ _ _ _ _ _ h, pullback.lift_fst_assoc, Category.assoc]
  · intro T x g h
    rw [coneAct_V_assoc _ _ _ _ _ _ _ _ h]
    simp only [Category.assoc, coneStr_V, haV, pullback.lift_fst_assoc]
  · intro T a x g h
    rw [coneAct_U_assoc _ _ _ _ _ _ _ _ _ h]
    simp only [Category.assoc, coneStr_U, haU, pullback.lift_fst_assoc]

omit hf haU hfa in
/-- The action is unital, given unital actions on `U` and `V`. -/
theorem coneAct_unit (e : B ⟶ G) (he : e ≫ pG = 𝟙 B)
    (hU1 : ∀ {T : Scheme.{0}} (x : T ⟶ U), pullback.lift x (x ≫ pU ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫ aU = x)
    (hV1 : ∀ {T : Scheme.{0}} (x : T ⟶ V), pullback.lift x (x ≫ pV ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫ aV = x)
    (c : T ⟶ coneObj B U V s) :
    pullback.lift c (c ≫ coneStrApp pU pV s ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫
        coneAct pU pV pG aU aV s = c := by
  apply cone_pure_ext c
  · intro P q b hb
    rw [← Category.assoc, comp_pullbackLift, liftEq hb (show q ≫ c ≫ coneStrApp pU pV s ≫ e = b ≫ e by
      rw [reassoc_of% hb, coneStr_inl_assoc]), coneAct_base _ _ _ _ _ _ _ _
        (by rw [Category.assoc, he, Category.comp_id]), hb]
  · intro P q x hx
    rw [← Category.assoc, comp_pullbackLift, liftEq hx (show q ≫ c ≫ coneStrApp pU pV s ≫ e = x ≫ pV ≫ e by
      rw [reassoc_of% hx, coneStr_V_assoc]), coneAct_V _ _ _ _ _ _ _ _
        (by rw [Category.assoc, Category.assoc, he, Category.comp_id]), reassoc_of% (hV1 x), hx]
  · intro P q a x hx
    rw [← Category.assoc, comp_pullbackLift, liftEq hx (show q ≫ c ≫ coneStrApp pU pV s ≫ e = x ≫ pU ≫ e by
      rw [reassoc_of% hx, coneStr_U_assoc]), coneAct_U _ _ _ _ _ _ _ _ _
        (by rw [Category.assoc, Category.assoc, he, Category.comp_id]), reassoc_of% (hU1 x), hx]

omit hf haU hfa in
/-- The action is associative, given associative actions on `U` and `V`. -/
theorem coneAct_assoc (μ : pullback pG pG ⟶ G) (hμ : μ ≫ pG = pullback.fst _ _ ≫ pG)
    (haV : aV ≫ pV = pullback.fst _ _ ≫ pV) (haU : aU ≫ pU = pullback.fst _ _ ≫ pU)
    (hUa : ∀ {T : Scheme.{0}} (x : T ⟶ U) (g h : T ⟶ G) (hxg : x ≫ pU = g ≫ pG)
      (hgh : g ≫ pG = h ≫ pG),
      pullback.lift (pullback.lift x g hxg ≫ aU) h
          (by rw [Category.assoc, haU, pullback.lift_fst_assoc, hxg, hgh]) ≫ aU =
        pullback.lift x (pullback.lift g h hgh ≫ μ)
          (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg]) ≫ aU)
    (hVa : ∀ {T : Scheme.{0}} (x : T ⟶ V) (g h : T ⟶ G) (hxg : x ≫ pV = g ≫ pG)
      (hgh : g ≫ pG = h ≫ pG),
      pullback.lift (pullback.lift x g hxg ≫ aV) h
          (by rw [Category.assoc, haV, pullback.lift_fst_assoc, hxg, hgh]) ≫ aV =
        pullback.lift x (pullback.lift g h hgh ≫ μ)
          (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg]) ≫ aV)
    (c : T ⟶ coneObj B U V s) (g h : T ⟶ G) (hcg : c ≫ coneStrApp pU pV s = g ≫ pG)
    (hgh : g ≫ pG = h ≫ pG) :
    pullback.lift (pullback.lift c g hcg ≫ coneAct pU pV pG aU aV s) h
        (by rw [Category.assoc, coneAct_str _ _ _ _ _ haV haU, pullback.lift_fst_assoc, hcg,
          hgh]) ≫ coneAct pU pV pG aU aV s =
      pullback.lift c (pullback.lift g h hgh ≫ μ)
        (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hcg]) ≫ coneAct pU pV pG aU aV s := by
  have hgh' : ∀ {P : Scheme.{0}} (q : P ⟶ T), (q ≫ g) ≫ pG = (q ≫ h) ≫ pG := fun q => by
    rw [Category.assoc, hgh, Category.assoc]
  have hμq : ∀ {P : Scheme.{0}} (q : P ⟶ T),
      q ≫ pullback.lift g h hgh ≫ μ = pullback.lift (q ≫ g) (q ≫ h) (hgh' q) ≫ μ := fun q => by
    rw [← Category.assoc, comp_pullbackLift]
  apply cone_pure_ext c
  · intro P q b hb
    have hbg : b = (q ≫ g) ≫ pG := by
      have := q ≫= hcg; rw [reassoc_of% hb, coneStr_inl, Category.comp_id] at this
      rw [this, Category.assoc]
    have hin : q ≫ pullback.lift c g hcg ≫ coneAct pU pV pG aU aV s = b ≫ coprod.inl := by
      rw [← Category.assoc, comp_pullbackLift, liftEq hb rfl, coneAct_base _ _ _ _ _ _ _ _ hbg]
    rw [← Category.assoc, comp_pullbackLift, liftEq hin rfl, coneAct_base _ _ _ _ _ _ _ _
      (by rw [hbg, hgh' q]), ← Category.assoc, comp_pullbackLift, liftEq hb (hμq q),
      coneAct_base _ _ _ _ _ _ _ _
        (by rw [Category.assoc (pullback.lift _ _ _), hμ, pullback.lift_fst_assoc, hbg])]
  · intro P q x hx
    have hxg : x ≫ pV = (q ≫ g) ≫ pG := by
      have := q ≫= hcg; rw [reassoc_of% hx, coneStr_V] at this
      rw [this, Category.assoc]
    have hin : q ≫ pullback.lift c g hcg ≫ coneAct pU pV pG aU aV s =
        (pullback.lift x (q ≫ g) hxg ≫ aV) ≫ coprod.inl ≫ coprod.inr := by
      rw [← Category.assoc, comp_pullbackLift, liftEq hx rfl, coneAct_V _ _ _ _ _ _ _ _ hxg,
        Category.assoc]
    rw [← Category.assoc, comp_pullbackLift, liftEq hin rfl, coneAct_V _ _ _ _ _ _ _ _
      (by rw [Category.assoc, haV, pullback.lift_fst_assoc, hxg, hgh' q]),
      reassoc_of% (hVa x (q ≫ g) (q ≫ h) hxg (hgh' q))]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift, liftEq hx (hμq q), coneAct_V _ _ _ _ _ _ _ _
        (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg])]
  · intro P q a x hx
    have hxg : x ≫ pU = (q ≫ g) ≫ pG := by
      have := q ≫= hcg; rw [reassoc_of% hx, coneStr_U] at this
      rw [this, Category.assoc]
    have hin : q ≫ pullback.lift c g hcg ≫ coneAct pU pV pG aU aV s =
        (pullback.lift x (q ≫ g) hxg ≫ aU) ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫
          coprod.inr := by
      rw [← Category.assoc, comp_pullbackLift, liftEq hx rfl, coneAct_U _ _ _ _ _ _ _ _ _ hxg,
        Category.assoc]
    rw [← Category.assoc, comp_pullbackLift, liftEq hin rfl, coneAct_U _ _ _ _ _ _ _ _ _
      (by rw [Category.assoc, haU, pullback.lift_fst_assoc, hxg, hgh' q]),
      reassoc_of% (hUa x (q ≫ g) (q ≫ h) hxg (hgh' q))]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift, liftEq hx (hμq q), coneAct_U _ _ _ _ _ _ _ _ _
        (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg])]

end generic

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {B : Scheme.{0}} {n : ℕ} {T : Scheme.{0}}

/-- The row action `A_n ×_B G_n ⟶ A_n` on schemes. -/
noncomputable abbrev actA (B : Scheme.{0}) (n : ℕ) : pullback (pA B n) (glStr B n) ⟶ AffA B n :=
  (glAct (B := B) (n := n)).left

/-- The unit section of `G_n`. -/
noncomputable abbrev glE (B : Scheme.{0}) (n : ℕ) : B ⟶ (GLn B n).left :=
  (η : 𝟙_ (Over B) ⟶ GLn B n).left

/-- The multiplication of `G_n`. -/
noncomputable abbrev glM (B : Scheme.{0}) (n : ℕ) :
    pullback (glStr B n) (glStr B n) ⟶ (GLn B n).left :=
  (μ : GLn B n ⊗ GLn B n ⟶ GLn B n).left

lemma glE_str : glE B n ≫ glStr B n = 𝟙 B := Over.w (η : 𝟙_ (Over B) ⟶ GLn B n)

lemma glM_str : glM B n ≫ glStr B n = pullback.fst _ _ ≫ glStr B n :=
  Over.w (μ : GLn B n ⊗ GLn B n ⟶ GLn B n)

lemma actA_over : actA B n ≫ pA B n = pullback.fst _ _ ≫ pA B n := Over.w glAct

lemma actA_unit (x : T ⟶ AffA B n) :
    pullback.lift x (x ≫ pA B n ≫ glE B n)
      (by rw [Category.assoc, Category.assoc, glE_str, Category.comp_id]) ≫ actA B n = x := by
  have := congrArg CommaMorphism.left (glAct_one (B := B) (n := n) (T := Over.mk (x ≫ pA B n))
    (Over.homMk x rfl))
  exact this

lemma actA_mul (x : T ⟶ AffA B n) (g h : T ⟶ (GLn B n).left) (hxg : x ≫ pA B n = g ≫ glStr B n)
    (hgh : g ≫ glStr B n = h ≫ glStr B n) :
    pullback.lift (pullback.lift x g hxg ≫ actA B n) h
        (by rw [Category.assoc, actA_over, pullback.lift_fst_assoc, hxg, hgh]) ≫ actA B n =
      pullback.lift x (pullback.lift g h hgh ≫ glM B n)
        (by rw [Category.assoc, glM_str, pullback.lift_fst_assoc, hxg]) ≫ actA B n := by
  have := congrArg CommaMorphism.left (glAct_mul (B := B) (n := n) (T := Over.mk (x ≫ pA B n))
    (Over.homMk x rfl) (Over.homMk g hxg.symm) (Over.homMk h (hgh.symm.trans hxg.symm)))
  exact this

/-- The induced action on the punctured space `U_n`. -/
noncomputable def actU (B : Scheme.{0}) (n : ℕ) : pullback (pU B n) (glStr B n) ⟶ AffU B n :=
  IsOpenImmersion.lift (puncturedOpens B n).ι
    (pullback.map _ _ _ _ (puncturedOpens B n).ι (𝟙 _) (𝟙 B) (by rw [Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp]) ≫ actA B n) (by
    obtain ⟨y, hy⟩ := glAct_punctured (B := B) (n := n)
      (T := Over.mk (pullback.fst (pU B n) (glStr B n) ≫ pU B n))
      (Over.homMk (pullback.fst _ _ ≫ (puncturedOpens B n).ι) (by simp))
      (Over.homMk (pullback.snd _ _) pullback.condition.symm)
      ⟨pullback.fst _ _, rfl⟩
    refine range_subset_of_factor y (hy.trans ?_)
    rw [Over.comp_left, Over.lift_left]
    congr 1)

@[reassoc] lemma actU_ι :
    actU B n ≫ (puncturedOpens B n).ι =
      pullback.map _ _ _ _ (puncturedOpens B n).ι (𝟙 _) (𝟙 B) (by rw [Category.comp_id])
        (by rw [Category.comp_id, Category.id_comp]) ≫ actA B n :=
  IsOpenImmersion.lift_fac _ _ _

lemma actU_over : actU B n ≫ pU B n = pullback.fst _ _ ≫ pU B n := by
  change actU B n ≫ (puncturedOpens B n).ι ≫ pA B n = pullback.fst _ _ ≫ (puncturedOpens B n).ι ≫ pA B n
  rw [actU_ι_assoc, actA_over, pbMap_fst_assoc]

lemma actU_unit (x : T ⟶ AffU B n) :
    pullback.lift x (x ≫ pU B n ≫ glE B n)
      (by rw [Category.assoc, Category.assoc, glE_str, Category.comp_id]) ≫ actU B n = x := by
  apply U_ext
  simp only [Category.assoc, actU_ι, lift_pbMap_assoc, Category.comp_id]
  exact actA_unit _

lemma actU_mul (x : T ⟶ AffU B n) (g h : T ⟶ (GLn B n).left) (hxg : x ≫ pU B n = g ≫ glStr B n)
    (hgh : g ≫ glStr B n = h ≫ glStr B n) :
    pullback.lift (pullback.lift x g hxg ≫ actU B n) h
        (by rw [Category.assoc, actU_over, pullback.lift_fst_assoc, hxg, hgh]) ≫ actU B n =
      pullback.lift x (pullback.lift g h hgh ≫ glM B n)
        (by rw [Category.assoc, glM_str, pullback.lift_fst_assoc, hxg]) ≫ actU B n := by
  apply U_ext
  simp only [Category.assoc, actU_ι, lift_pbMap_assoc, Category.comp_id]
  exact actA_mul _ _ _ _ _

variable (B n)

/-- The degree-`s` action of `G_n` on `D^n_s`,
the right coordinate action on the affine and punctured summands and trivial on the basepoint. -/
noncomputable def actD (s : SimplexCategory) :
    pullback (splitStr (σD B n s)) (glStr B n) ⟶ DTarget B n s :=
  coneAct (pU B n) (pA B n) (glStr B n) (actU B n) (actA B n) s

lemma actD_base (s : SimplexCategory) {T : Scheme.{0}} (b : T ⟶ B) (g : T ⟶ (GLn B n).left)
    (h : b = g ≫ glStr B n) :
    pullback.lift (b ≫ coprod.inl) g (by rw [Category.assoc, inl_splitStr, Category.comp_id, h]) ≫
      actD B n s = b ≫ coprod.inl :=
  coneAct_base _ _ _ _ _ s b g h

lemma actD_str (s : SimplexCategory) :
    actD B n s ≫ splitStr (σD B n s) = pullback.fst _ _ ≫ splitStr (σD B n s) :=
  coneAct_str _ _ _ _ _ actA_over actU_over

lemma actD_natural {r s : SimplexCategory} (α : r ⟶ s) :
    pullback.map _ _ _ _ (coneMap (pU B n) (puncturedOpens B n).ι α) (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id]; exact (coneMap_coneStrApp (pU B n) (pA B n) _ rfl α).symm)
        (by rw [Category.comp_id, Category.id_comp]) ≫ actD B n r =
      actD B n s ≫ coneMap (pU B n) (puncturedOpens B n).ι α :=
  coneAct_natural _ _ _ _ _ _ rfl actU_over (actU_ι (B := B) (n := n)).symm α

lemma actD_unit (s : SimplexCategory) {T : Scheme.{0}} (c : T ⟶ coneObj B (AffU B n) (AffA B n) s) :
    pullback.lift c (c ≫ splitStr (σD B n s) ≫ glE B n)
      (by rw [Category.assoc, Category.assoc, glE_str, Category.comp_id]) ≫ actD B n s = c :=
  coneAct_unit _ _ _ _ _ (glE B n) glE_str (fun x => actU_unit x) (fun x => actA_unit x) c

lemma actD_assoc (s : SimplexCategory) {T : Scheme.{0}}
    (c : T ⟶ coneObj B (AffU B n) (AffA B n) s) (g h : T ⟶ (GLn B n).left)
    (hcg : c ≫ splitStr (σD B n s) = g ≫ glStr B n)
    (hgh : g ≫ glStr B n = h ≫ glStr B n) :
    pullback.lift (pullback.lift c g hcg ≫ actD B n s) h
        (by rw [Category.assoc, actD_str, pullback.lift_fst_assoc, hcg, hgh]) ≫ actD B n s =
      pullback.lift c (pullback.lift g h hgh ≫ glM B n)
        (by rw [Category.assoc, glM_str, pullback.lift_fst_assoc, hcg]) ≫ actD B n s :=
  coneAct_assoc _ _ _ _ _ (glM B n) glM_str actA_over actU_over
    (fun x g h hxg hgh => actU_mul x g h hxg hgh) (fun x g h hxg hgh => actA_mul x g h hxg hgh)
    c g h hcg hgh

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {B : Scheme.{0}} {i j : ℕ} {T : Scheme.{0}}

lemma affConcat_left : (affConcat (B := B) (i := i) (j := j)).left = concatHom B i j := by
  apply AffineSpace.hom_ext
  · exact (Over.w affConcat).trans (concatHom_over_fst i j).symm
  · intro k
    have := congrFun (affConcat_points (B := B) (i := i) (j := j)
      (T := AffOver B i ⊗ AffOver B j) (fst _ _) (snd _ _)) k
    rw [lift_fst_snd, Category.id_comp] at this
    change (affConcat (B := B) (i := i) (j := j)).left.appTop _ = _ at this
    rw [this, concatHom_appTop_coord]
    rfl

/-- The block homomorphism `G_i ×_B G_j ⟶ G_{i+j}` on schemes. -/
noncomputable abbrev glBlockS (B : Scheme.{0}) (i j : ℕ) :
    pullback (glStr B i) (glStr B j) ⟶ (GLn B (i + j)).left :=
  (glBlock (B := B) (i := i) (j := j)).left

lemma glBlockS_str : glBlockS B i j ≫ glStr B (i + j) = pullback.fst _ _ ≫ glStr B i :=
  Over.w glBlock

/-- Scheme form of `concat(x g, y h) = concat(x, y) · diag(g, h)`. -/
lemma concat_act (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (hxg : x ≫ pA B i = g ≫ glStr B i)
    (hyh : y ≫ pA B j = h ≫ glStr B j) (hxy : x ≫ pA B i = y ≫ pA B j) :
    pullback.lift (pullback.lift x g hxg ≫ actA B i) (pullback.lift y h hyh ≫ actA B j)
        (by rw [Category.assoc, Category.assoc, actA_over, actA_over, pullback.lift_fst_assoc,
          pullback.lift_fst_assoc, hxy]) ≫ concatHom B i j =
      pullback.lift (pullback.lift x y hxy ≫ concatHom B i j)
        (pullback.lift g h (by rw [← hxg, ← hyh, hxy]) ≫ glBlockS B i j)
        (by rw [Category.assoc, Category.assoc, concatHom_over_fst, glBlockS_str,
          pullback.lift_fst_assoc, pullback.lift_fst_assoc, hxg]) ≫ actA B (i + j) := by
  have := congrArg CommaMorphism.left (glAct_concat (B := B) (i := i) (j := j)
    (T := Over.mk (x ≫ pA B i)) (Over.homMk x rfl) (Over.homMk y hxy.symm)
    (Over.homMk g hxg.symm) (Over.homMk h (hyh.symm.trans hxy.symm)))
  simp only [Over.comp_left, Over.lift_left, affConcat_left] at this
  exact this

variable {n : ℕ} {s : SimplexCategory}

lemma actD_KA (x : T ⟶ AffA B n) (g : T ⟶ (GLn B n).left) (h : x ≫ pA B n = g ≫ glStr B n) :
    pullback.lift (KA n s x) g (by erw [KA_str]; exact h) ≫ actD B n s =
      KA n s (pullback.lift x g h ≫ actA B n) := by
  simp only [KA, inA]
  exact coneAct_V _ _ _ _ _ s x g h

lemma actD_KU (c : s ⟶ ⦋1⦌) (x : T ⟶ AffU B n) (g : T ⟶ (GLn B n).left)
    (h : x ≫ pU B n = g ≫ glStr B n) :
    pullback.lift (KU n c x) g (by erw [KU_str]; exact h) ≫ actD B n s =
      KU n c (pullback.lift x g h ≫ actU B n) := by
  simp only [KU, lab]
  exact coneAct_lab _ _ _ _ _ _ rfl actU_over (actU_ι (B := B) (n := n)).symm c x g h

lemma actD_inl (b : T ⟶ B) (g : T ⟶ (GLn B n).left) (h : b = g ≫ glStr B n) :
    pullback.lift (b ≫ coprod.inl) g (by erw [Category.assoc, inl_splitStr, Category.comp_id, h]) ≫
      actD B n s = b ≫ coprod.inl :=
  coneAct_base _ _ _ _ _ s b g h

lemma actD_str' (c : T ⟶ DTarget B n s) (g : T ⟶ (GLn B n).left)
    (h : c ≫ splitStr (σD B n s) = g ≫ glStr B n) :
    (pullback.lift c g h ≫ actD B n s) ≫ splitStr (σD B n s) =
      c ≫ splitStr (σD B n s) := by
  rw [Category.assoc, actD_str, pullback.lift_fst_assoc]

variable (s) in
/-- Act on both factors, then multiply: `τ̃(x g, y h)`. -/
noncomputable def eqL (c₁ : T ⟶ DTarget B i s) (c₂ : T ⟶ DTarget B j s) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ : c₁ ≫ splitStr (σD B i s) = g ≫ glStr B i)
    (h₂ : c₂ ≫ splitStr (σD B j s) = h ≫ glStr B j)
    (h₁₂ : c₁ ≫ splitStr (σD B i s) = c₂ ≫ splitStr (σD B j s)) :
    T ⟶ DTarget B (i + j) s :=
  pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B j s))
    (pullback.lift c₁ g h₁ ≫ actD B i s) (pullback.lift c₂ h h₂ ≫ actD B j s)
    ((actD_str' c₁ g h₁).trans (h₁₂.trans (actD_str' c₂ h h₂).symm)) ≫
    smashQ (σD B i s) (σD B j s) ≫ coneProdApp s

lemma blk_cond {c₁ : T ⟶ DTarget B i s} {c₂ : T ⟶ DTarget B j s} {g : T ⟶ (GLn B i).left}
    {h : T ⟶ (GLn B j).left} (h₁ : c₁ ≫ splitStr (σD B i s) = g ≫ glStr B i)
    (h₂ : c₂ ≫ splitStr (σD B j s) = h ≫ glStr B j)
    (h₁₂ : c₁ ≫ splitStr (σD B i s) = c₂ ≫ splitStr (σD B j s)) :
    g ≫ glStr B i = h ≫ glStr B j := h₁.symm.trans (h₁₂.trans h₂)

lemma eqR_cond {c₁ : T ⟶ DTarget B i s} {c₂ : T ⟶ DTarget B j s} {g : T ⟶ (GLn B i).left}
    {h : T ⟶ (GLn B j).left} (h₁ : c₁ ≫ splitStr (σD B i s) = g ≫ glStr B i)
    (h₂ : c₂ ≫ splitStr (σD B j s) = h ≫ glStr B j)
    (h₁₂ : c₁ ≫ splitStr (σD B i s) = c₂ ≫ splitStr (σD B j s)) :
    (pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B j s)) c₁ c₂ h₁₂ ≫
        smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) ≫ splitStr (σD B (i + j) s) =
      (pullback.lift g h (blk_cond h₁ h₂ h₁₂) ≫ glBlockS B i j) ≫ glStr B (i + j) := by
  rw [Category.assoc, cpQ_str]
  erw [pullback.lift_fst_assoc]
  rw [Category.assoc, glBlockS_str, pullback.lift_fst_assoc]
  exact h₁

variable (s) in
/-- Multiply, then act by the block matrix: `τ̃(x, y) · diag(g, h)`. -/
noncomputable def eqR (c₁ : T ⟶ DTarget B i s) (c₂ : T ⟶ DTarget B j s) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ : c₁ ≫ splitStr (σD B i s) = g ≫ glStr B i)
    (h₂ : c₂ ≫ splitStr (σD B j s) = h ≫ glStr B j)
    (h₁₂ : c₁ ≫ splitStr (σD B i s) = c₂ ≫ splitStr (σD B j s)) :
    T ⟶ DTarget B (i + j) s :=
  pullback.lift (pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B j s)) c₁ c₂ h₁₂ ≫
      smashQ (σD B i s) (σD B j s) ≫ coneProdApp s)
    (pullback.lift g h (blk_cond h₁ h₂ h₁₂) ≫ glBlockS B i j) (eqR_cond h₁ h₂ h₁₂) ≫
    actD B (i + j) s

lemma eqL_congr {c₁ c₁' : T ⟶ DTarget B i s} {c₂ c₂' : T ⟶ DTarget B j s}
    {g g' : T ⟶ (GLn B i).left} {h h' : T ⟶ (GLn B j).left} (e₁ : c₁ = c₁') (e₂ : c₂ = c₂')
    (e₃ : g = g') (e₄ : h = h') (h₁ h₂ h₁₂) :
    eqL s c₁ c₂ g h h₁ h₂ h₁₂ = eqL s c₁' c₂' g' h' (by subst e₁ e₃; exact h₁)
      (by subst e₂ e₄; exact h₂) (by subst e₁ e₂; exact h₁₂) := by
  subst e₁ e₂ e₃ e₄; rfl

lemma eqR_congr {c₁ c₁' : T ⟶ DTarget B i s} {c₂ c₂' : T ⟶ DTarget B j s}
    {g g' : T ⟶ (GLn B i).left} {h h' : T ⟶ (GLn B j).left} (e₁ : c₁ = c₁') (e₂ : c₂ = c₂')
    (e₃ : g = g') (e₄ : h = h') (h₁ h₂ h₁₂) :
    eqR s c₁ c₂ g h h₁ h₂ h₁₂ = eqR s c₁' c₂' g' h' (by subst e₁ e₃; exact h₁)
      (by subst e₂ e₄; exact h₂) (by subst e₁ e₂; exact h₁₂) := by
  subst e₁ e₂ e₃ e₄; rfl

lemma eqL_comp {P : Scheme.{0}} (q : P ⟶ T) (c₁ : T ⟶ DTarget B i s) (c₂ : T ⟶ DTarget B j s)
    (g : T ⟶ (GLn B i).left) (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    q ≫ eqL s c₁ c₂ g h h₁ h₂ h₁₂ = eqL s (q ≫ c₁) (q ≫ c₂) (q ≫ g) (q ≫ h)
      (by rw [Category.assoc, h₁, Category.assoc]) (by rw [Category.assoc, h₂, Category.assoc])
      (by rw [Category.assoc, h₁₂, Category.assoc]) := by
  simp only [eqL, ← Category.assoc, comp_pullbackLift]

lemma eqR_comp {P : Scheme.{0}} (q : P ⟶ T) (c₁ : T ⟶ DTarget B i s) (c₂ : T ⟶ DTarget B j s)
    (g : T ⟶ (GLn B i).left) (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    q ≫ eqR s c₁ c₂ g h h₁ h₂ h₁₂ = eqR s (q ≫ c₁) (q ≫ c₂) (q ≫ g) (q ≫ h)
      (by rw [Category.assoc, h₁, Category.assoc]) (by rw [Category.assoc, h₂, Category.assoc])
      (by rw [Category.assoc, h₁₂, Category.assoc]) := by
  simp only [eqR, ← Category.assoc, comp_pullbackLift]

lemma eq_AA (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s (KA i s x) (KA j s y) g h h₁ h₂ h₁₂ = eqR s (KA i s x) (KA j s y) g h h₁ h₂ h₁₂ := by
  have hx : x ≫ pA B i = g ≫ glStr B i := (KA_str i x).symm.trans h₁
  have hy : y ≫ pA B j = h ≫ glStr B j := (KA_str j y).symm.trans h₂
  have hxy : x ≫ pA B i = y ≫ pA B j := (KA_str i x).symm.trans (h₁₂.trans (KA_str j y))
  unfold eqL eqR
  rw [liftEq (actD_KA x g hx) (actD_KA y h hy),
    tauK_AA _ _ (by rw [Category.assoc, Category.assoc, actA_over, actA_over,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hxy]),
    liftEq (tauK_AA x y hxy) rfl,
    actD_KA _ _ (by rw [Category.assoc, Category.assoc, concatHom_over_fst, glBlockS_str,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hx]),
    concat_act x y g h hx hy hxy]

lemma actU_pt {m : ℕ} (y : T ⟶ AffU B m) (h : T ⟶ (GLn B m).left) (hy : y ≫ pU B m = h ≫ glStr B m) :
    (pullback.lift y h hy ≫ actU B m) ≫ (puncturedOpens B m).ι =
      pullback.lift (y ≫ (puncturedOpens B m).ι) h (by rw [Category.assoc]; exact hy) ≫
        actA B m := by
  rw [Category.assoc, actU_ι, lift_pbMap_assoc]
  congr 1

lemma eq_AU (x : T ⟶ AffA B i) (c : s ⟶ ⦋1⦌) (y : T ⟶ AffU B j) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s (KA i s x) (KU j c y) g h h₁ h₂ h₁₂ = eqR s (KA i s x) (KU j c y) g h h₁ h₂ h₁₂ := by
  have hx : x ≫ pA B i = g ≫ glStr B i := (KA_str i x).symm.trans h₁
  have hy : y ≫ pU B j = h ≫ glStr B j := (KU_str j c y).symm.trans h₂
  have hxy : x ≫ pA B i = y ≫ pU B j := (KA_str i x).symm.trans (h₁₂.trans (KU_str j c y))
  unfold eqL eqR
  rw [liftEq (actD_KA x g hx) (actD_KU c y h hy),
    tauK_AU _ _ _ (by rw [Category.assoc, Category.assoc, actA_over, actU_over,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hxy]),
    liftEq (tauK_AU x c y hxy) rfl,
    actD_KU _ _ _ (by rw [Category.assoc, Category.assoc, concatAU_pU, glBlockS_str,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hx])]
  congr 1
  apply U_ext
  conv_rhs => rw [actU_pt, liftEq ((Category.assoc _ _ _).trans (lift_concatAU_hom x y hxy)) rfl]
  conv_lhs => rw [Category.assoc, lift_concatAU_hom, liftEq rfl (actU_pt y h hy)]
  exact concat_act x _ g h hx (by rw [Category.assoc]; exact hy) (by rw [hxy, Category.assoc])

lemma eq_UA (c : s ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s (KU i c x) (KA j s y) g h h₁ h₂ h₁₂ = eqR s (KU i c x) (KA j s y) g h h₁ h₂ h₁₂ := by
  have hx : x ≫ pU B i = g ≫ glStr B i := (KU_str i c x).symm.trans h₁
  have hy : y ≫ pA B j = h ≫ glStr B j := (KA_str j y).symm.trans h₂
  have hxy : x ≫ pU B i = y ≫ pA B j := (KU_str i c x).symm.trans (h₁₂.trans (KA_str j y))
  unfold eqL eqR
  rw [liftEq (actD_KU c x g hx) (actD_KA y h hy),
    tauK_UA _ _ _ (by rw [Category.assoc, Category.assoc, actU_over, actA_over,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hxy]),
    liftEq (tauK_UA c x y hxy) rfl,
    actD_KU _ _ _ (by rw [Category.assoc, Category.assoc, concatUA_pU, glBlockS_str,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hx])]
  congr 1
  apply U_ext
  conv_rhs => rw [actU_pt, liftEq ((Category.assoc _ _ _).trans (lift_concatUA_hom x y hxy)) rfl]
  conv_lhs => rw [Category.assoc, lift_concatUA_hom, liftEq (actU_pt x g hx) rfl]
  exact concat_act _ y g h (by rw [Category.assoc]; exact hx) hy (by rw [Category.assoc, hxy])

lemma eq_UU (b c : s ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s (KU i b x) (KU j c y) g h h₁ h₂ h₁₂ = eqR s (KU i b x) (KU j c y) g h h₁ h₂ h₁₂ := by
  have hx : x ≫ pU B i = g ≫ glStr B i := (KU_str i b x).symm.trans h₁
  have hy : y ≫ pU B j = h ≫ glStr B j := (KU_str j c y).symm.trans h₂
  have hxy : x ≫ pU B i = y ≫ pU B j := (KU_str i b x).symm.trans (h₁₂.trans (KU_str j c y))
  unfold eqL eqR
  rw [liftEq (actD_KU b x g hx) (actD_KU c y h hy),
    tauK_UU _ _ _ _ (by rw [Category.assoc, Category.assoc, actU_over, actU_over,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hxy]),
    liftEq (tauK_UU b c x y hxy) rfl,
    actD_KU _ _ _ (by rw [Category.assoc, Category.assoc, concatUU_pU, glBlockS_str,
      pullback.lift_fst_assoc, pullback.lift_fst_assoc, hx])]
  congr 1
  apply U_ext
  conv_rhs => rw [actU_pt, liftEq ((Category.assoc _ _ _).trans (lift_concatUU_hom x y hxy)) rfl]
  conv_lhs => rw [Category.assoc, lift_concatUU_hom, liftEq (actU_pt x g hx) (actU_pt y h hy)]
  exact concat_act _ _ g h (by rw [Category.assoc]; exact hx) (by rw [Category.assoc]; exact hy)
    (by simp only [Category.assoc]; exact hxy)

lemma eq_base_left (b : T ⟶ B) (c₂ : T ⟶ DTarget B j s) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s (b ≫ coprod.inl) c₂ g h h₁ h₂ h₁₂ = eqR s (b ≫ coprod.inl) c₂ g h h₁ h₂ h₁₂ := by
  have hb : b = g ≫ glStr B i := by
    have := h₁; rwa [Category.assoc, inl_splitStr, Category.comp_id] at this
  have e : pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B j s)) (b ≫ coprod.inl) c₂
      h₁₂ ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s = b ≫ coprod.inl := by
    rw [lift_smashQ_of_left_assoc _ _ _ b rfl, inl_coneProdApp]
  unfold eqL eqR
  rw [liftEq (actD_inl b g hb) rfl, lift_smashQ_of_left_assoc _ _ _ b rfl, inl_coneProdApp,
    liftEq e rfl, actD_inl _ _ (by rw [Category.assoc, glBlockS_str, pullback.lift_fst_assoc, hb])]

lemma eq_base_right (c₁ : T ⟶ DTarget B i s) (b : T ⟶ B) (g : T ⟶ (GLn B i).left)
    (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s c₁ (b ≫ coprod.inl) g h h₁ h₂ h₁₂ = eqR s c₁ (b ≫ coprod.inl) g h h₁ h₂ h₁₂ := by
  have hb : b = h ≫ glStr B j := by
    have := h₂; rwa [Category.assoc, inl_splitStr, Category.comp_id] at this
  have hb' : b = g ≫ glStr B i := hb.trans (blk_cond h₁ h₂ h₁₂).symm
  have e : pullback.lift (f := splitStr (σD B i s)) (g := splitStr (σD B j s)) c₁ (b ≫ coprod.inl)
      h₁₂ ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s = b ≫ coprod.inl := by
    rw [lift_smashQ_of_right_assoc _ _ _ b rfl, inl_coneProdApp]
  unfold eqL eqR
  rw [liftEq rfl (actD_inl b h hb), lift_smashQ_of_right_assoc _ _ _ b rfl, inl_coneProdApp,
    liftEq e rfl, actD_inl _ _ (by rw [Category.assoc, glBlockS_str, pullback.lift_fst_assoc, hb'])]

/-- Equivariance of `τ̃`: the cone product is
equivariant for the block homomorphism `G_i ×_B G_j ⟶ G_{i+j}`,
`τ̃(c₁ · g, c₂ · h) = τ̃(c₁, c₂) · diag(g, h)` on all points. -/
theorem coneProd_glEquivariant (c₁ : T ⟶ DTarget B i s) (c₂ : T ⟶ DTarget B j s)
    (g : T ⟶ (GLn B i).left) (h : T ⟶ (GLn B j).left) (h₁ h₂ h₁₂) :
    eqL s c₁ c₂ g h h₁ h₂ h₁₂ = eqR s c₁ c₂ g h h₁ h₂ h₁₂ := by
  apply cone_pure_ext c₁
  · intro P q b hb
    rw [eqL_comp, eqR_comp, eqL_congr hb rfl rfl rfl, eqR_congr hb rfl rfl rfl]
    exact eq_base_left _ _ _ _ _ _ _
  · intro P q x hx
    rw [eqL_comp, eqR_comp]
    apply cone_pure_ext (q ≫ c₂)
    · intro P' q' b hb
      rw [eqL_comp, eqR_comp, eqL_congr rfl hb rfl rfl, eqR_congr rfl hb rfl rfl]
      exact eq_base_right _ _ _ _ _ _ _
    · intro P' q' y hy
      have e₁ : q' ≫ q ≫ c₁ = KA i s (q' ≫ x) := by rw [hx]; simp only [KA, inA, Category.assoc]
      have e₂ : q' ≫ q ≫ c₂ = KA j s y := by rw [hy]; rfl
      rw [eqL_comp, eqR_comp, eqL_congr e₁ e₂ rfl rfl, eqR_congr e₁ e₂ rfl rfl]
      exact eq_AA _ _ _ _ _ _ _
    · intro P' q' a y hy
      have e₁ : q' ≫ q ≫ c₁ = KA i s (q' ≫ x) := by rw [hx]; simp only [KA, inA, Category.assoc]
      have e₂ : q' ≫ q ≫ c₂ = KU j a.1 y := by
        rw [hy, ← inU_inr_KU]; simp only [inU, Category.assoc]
      rw [eqL_comp, eqR_comp, eqL_congr e₁ e₂ rfl rfl, eqR_congr e₁ e₂ rfl rfl]
      exact eq_AU _ _ _ _ _ _ _ _
  · intro P q a x hx
    rw [eqL_comp, eqR_comp]
    apply cone_pure_ext (q ≫ c₂)
    · intro P' q' b hb
      rw [eqL_comp, eqR_comp, eqL_congr rfl hb rfl rfl, eqR_congr rfl hb rfl rfl]
      exact eq_base_right _ _ _ _ _ _ _
    · intro P' q' y hy
      have e₁ : q' ≫ q ≫ c₁ = KU i a.1 (q' ≫ x) := by
        rw [hx, ← inU_inr_KU]; simp only [inU, Category.assoc]
      have e₂ : q' ≫ q ≫ c₂ = KA j s y := by rw [hy]; rfl
      rw [eqL_comp, eqR_comp, eqL_congr e₁ e₂ rfl rfl, eqR_congr e₁ e₂ rfl rfl]
      exact eq_UA _ _ _ _ _ _ _ _
    · intro P' q' b y hy
      have e₁ : q' ≫ q ≫ c₁ = KU i a.1 (q' ≫ x) := by
        rw [hx, ← inU_inr_KU]; simp only [inU, Category.assoc]
      have e₂ : q' ≫ q ≫ c₂ = KU j b.1 y := by
        rw [hy, ← inU_inr_KU]; simp only [inU, Category.assoc]
      rw [eqL_comp, eqR_comp, eqL_congr e₁ e₂ rfl rfl, eqR_congr e₁ e₂ rfl rfl]
      exact eq_UU _ _ _ _ _ _ _ _ _

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- The iterated cone product
`E^{n+1} = (D^1)^{∧ (n+1)} ⟶ D^{n+1}`, `τ̃_{n,1} ∘ (τ̃_iter ∧ 1)`. -/
noncomputable def iterTau (n : ℕ) :
    SplitSimplicial.Hom ((sphereSplitD B 1).smashPow n) (sphereSplitD B (n + 1)) :=
  match n with
  | 0 => SplitSimplicial.Hom.id _
  | n + 1 => (SplitSimplicial.smashHom (iterTau n) (SplitSimplicial.Hom.id _)).comp
      (coneProd (n + 1) 1)

lemma iterTau_zero : iterTau B 0 = SplitSimplicial.Hom.id _ := rfl

lemma iterTau_succ (n : ℕ) : iterTau B (n + 1) =
    (SplitSimplicial.smashHom (iterTau B n) (SplitSimplicial.Hom.id _)).comp (coneProd (n + 1) 1) :=
  rfl

end StableAdams.AlgebraicPermutativeCategories
