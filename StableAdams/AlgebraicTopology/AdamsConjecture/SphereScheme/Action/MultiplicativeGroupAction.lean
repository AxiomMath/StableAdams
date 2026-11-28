module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.ConeAction
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complement-level cone actions, and the `G_1`-actions on `S` and `D^1`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

section generic

variable {B U V G : Scheme.{0}} (pU : U ⟶ B) (pV : V ⟶ B) (pG : G ⟶ B)
  (aU : pullback pU pG ⟶ U) (aV : pullback pV pG ⟶ V) (s : SimplexCategory)

/-- The complement structure map `V ⨿ ∐_{mixed} U ⟶ B` of a cone. -/
noncomputable abbrev coneP : (V ⨿ ∐ fun _ : Mixed s => U) ⟶ B :=
  coprod.desc pV (Sigma.desc fun _ : Mixed s => pU)

lemma coneP_V : coprod.inl ≫ coneP pU pV s = pV := coprod.inl_desc _ _

lemma coneP_U (a : Mixed s) :
    Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coneP pU pV s = pU := by
  rw [coneP, coprod.inr_desc, Sigma.ι_desc]

/-- The action on the complement `V ⨿ ∐_{mixed} U` of a cone. -/
noncomputable def coneActCompl :
    pullback (coneP pU pV s) pG ⟶ (V ⨿ ∐ fun _ : Mixed s => U) :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneP pU pV s) pG)
    (pbT (coneP_V pU pV s) rfl ≫ aV ≫ coprod.inl)
    (sigmaDescL (coprod.inr ≫ coneP pU pV s) pG fun a =>
      pbT (coneP_U pU pV s a) rfl ≫ aU ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr)).1

lemma pbL₁_coneActCompl : pbL₁ (coneP pU pV s) pG ≫ coneActCompl pU pV pG aU aV s =
    pbT (coneP_V pU pV s) rfl ≫ aV ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneP pU pV s) pG) _ _).2.1

lemma pbL₂_coneActCompl : pbL₂ (coneP pU pV s) pG ≫ coneActCompl pU pV pG aU aV s =
    sigmaDescL (coprod.inr ≫ coneP pU pV s) pG (fun a =>
      pbT (coneP_U pU pV s a) rfl ≫ aU ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr) :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (coneP pU pV s) pG) _ _).2.2

variable {T : Scheme.{0}}

lemma coneActCompl_V (x : T ⟶ V) (g : T ⟶ G) (h : x ≫ pV = g ≫ pG) :
    pullback.lift (x ≫ coprod.inl) g (by rw [Category.assoc, coneP_V, h]) ≫
      coneActCompl pU pV pG aU aV s = pullback.lift x g h ≫ aV ≫ coprod.inl := by
  have e : pullback.lift (x ≫ coprod.inl) g (by rw [Category.assoc, coneP_V, h]) =
      pullback.lift (f := coprod.inl ≫ coneP pU pV s) (g := pG) x g (by rw [coneP_V, h]) ≫
        pbL₁ (coneP pU pV s) pG := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, pbL₁_coneActCompl, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

lemma coneActCompl_U (a : Mixed s) (x : T ⟶ U) (g : T ⟶ G) (h : x ≫ pU = g ≫ pG) :
    pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneP_U, h]) ≫ coneActCompl pU pV pG aU aV s =
      pullback.lift x g h ≫ aU ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr := by
  have e : pullback.lift (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr) g (by
        rw [Category.assoc, Category.assoc, coneP_U, h]) =
      pullback.lift (f := Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coneP pU pV s)
          (g := pG) x g (by rw [coneP_U, h]) ≫
        sigmaPieceL (coprod.inr ≫ coneP pU pV s) pG a ≫ pbL₂ (coneP pU pV s) pG := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, pbL₂_coneActCompl, sigmaPieceL_descL, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

variable {pU pV} {f : U ⟶ V} (hf : f ≫ pV = pU)

/-- The full pointed action induced by the complement action is the cone action. -/
theorem actFull_coneActCompl :
    SplitSimplicial.actFull (K := coneSplit pU pV f hf) pG s (coneActCompl pU pV pG aU aV s) =
      coneAct pU pV pG aU aV s := by
  refine coneAct_pb_ext pU pV pG (s := s) ?_ ?_ ?_
  · intro T b g h
    exact (SplitSimplicial.actFull_base (K := coneSplit pU pV f hf) pG s _ b g h).trans
      (coneAct_base _ _ _ _ _ s b g h).symm
  · intro T x g h
    refine (SplitSimplicial.actFull_inr (K := coneSplit pU pV f hf) pG s _ (x ≫ coprod.inl) g
      (by show (x ≫ coprod.inl) ≫ coneP pU pV s = g ≫ pG; rw [Category.assoc, coneP_V, h])).trans ?_
    refine Eq.trans ?_ (coneAct_V _ _ _ _ _ s x g h).symm
    erw [← Category.assoc, coneActCompl_V _ _ _ _ _ s x g h]
    erw [Category.assoc, Category.assoc]
  · intro T a x g h
    refine (SplitSimplicial.actFull_inr (K := coneSplit pU pV f hf) pG s _
      (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr) g
      (by
        show (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr) ≫ coneP pU pV s = g ≫ pG
        rw [Category.assoc, Category.assoc, coneP_U, h])).trans ?_
    refine Eq.trans ?_ (coneAct_U _ _ _ _ _ s a x g h).symm
    erw [← Category.assoc, coneActCompl_U _ _ _ _ _ s a x g h]
    erw [Category.assoc, Category.assoc, Category.assoc]

variable {s} {T : Scheme.{0}}

include hf in
/-- The complement action, followed by the inclusion, is the cone action on complement points. -/
lemma coneActCompl_inr (x : T ⟶ (V ⨿ ∐ fun _ : Mixed s => U)) (g : T ⟶ G)
    (h : x ≫ coneP pU pV s = g ≫ pG) :
    pullback.lift x g h ≫ coneActCompl pU pV pG aU aV s ≫ coprod.inr =
      pullback.lift (x ≫ coprod.inr) g (by
        show x ≫ coprod.inr ≫ coprod.desc (𝟙 B) (coneP pU pV s) = g ≫ pG
        rw [coprod.inr_desc, h]) ≫ coneAct pU pV pG aU aV s := by
  rw [← actFull_coneActCompl pG aU aV s hf]
  exact (SplitSimplicial.actFull_inr (K := coneSplit pU pV f hf) pG s _ x g h).symm

variable (haU : aU ≫ pU = pullback.fst _ _ ≫ pU) (haV : aV ≫ pV = pullback.fst _ _ ≫ pV)
  (hfa : pullback.map pU pG pV pG f (𝟙 G) (𝟙 B) (by rw [Category.comp_id, hf])
    (by rw [Category.comp_id, Category.id_comp]) ≫ aV = aU ≫ f)
  {e : B ⟶ G} (he : e ≫ pG = 𝟙 B) {μ : pullback pG pG ⟶ G}
  (hμ : μ ≫ pG = pullback.fst _ _ ≫ pG)
  (hU1 : ∀ {T : Scheme.{0}} (x : T ⟶ U), pullback.lift x (x ≫ pU ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫ aU = x)
  (hV1 : ∀ {T : Scheme.{0}} (x : T ⟶ V), pullback.lift x (x ≫ pV ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫ aV = x)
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

include haU haV in
lemma coneActCompl_p (s : SimplexCategory) :
    coneActCompl pU pV pG aU aV s ≫ coneP pU pV s = pullback.fst _ _ ≫ coneP pU pV s := by
  apply BinaryCofan.IsColimit.hom_ext (pbLIsColimit (coneP pU pV s) pG)
  · change pbL₁ _ _ ≫ _ = pbL₁ _ _ ≫ _
    rw [reassoc_of% (pbL₁_coneActCompl pU pV pG aU aV s), pbL₁_fst_assoc]
    simp only [coneP_V, haV, pbT_fst_assoc]
  · change pbL₂ _ _ ≫ _ = pbL₂ _ _ ≫ _
    rw [reassoc_of% (pbL₂_coneActCompl pU pV pG aU aV s), pbL₂_fst_assoc]
    refine sigmaL_hom_ext _ _ fun a => ?_
    rw [reassoc_of% (sigmaPieceL_descL _ _ _ a)]
    simp only [Category.assoc, coneP_U, haU, pbT_fst_assoc, sigmaPieceL, pbMap_fst_assoc]

lemma inr_coneStrApp (s : SimplexCategory) :
    coprod.inr ≫ coneStrApp pU pV s = coneP pU pV s := coprod.inr_desc _ _

include hf hU1 hV1 in
lemma coneActCompl_unit (s : SimplexCategory) {T : Scheme.{0}}
    (x : T ⟶ (V ⨿ ∐ fun _ : Mixed s => U)) :
    pullback.lift x (x ≫ coneP pU pV s ≫ e)
      (by rw [Category.assoc, Category.assoc, he, Category.comp_id]) ≫
      coneActCompl pU pV pG aU aV s = x := by
  apply (cancel_mono (coprod.inr : _ ⟶ B ⨿ (V ⨿ ∐ fun _ : Mixed s => U))).mp
  refine (Category.assoc _ _ _).trans ((coneActCompl_inr pG aU aV hf _ _ _).trans ?_)
  refine (congrArg (· ≫ coneAct pU pV pG aU aV s) (SplitSimplicial.liftEqG rfl (show
    x ≫ coneP pU pV s ≫ e = (x ≫ coprod.inr) ≫ coneStrApp pU pV s ≫ e by
      rw [Category.assoc, reassoc_of% (inr_coneStrApp (pU := pU) (pV := pV) s)]) _)).trans ?_
  exact coneAct_unit _ _ _ _ _ e he (fun x => hU1 x) (fun x => hV1 x) _

include hf haU haV hUa hVa in
lemma coneActCompl_assoc (s : SimplexCategory) {T : Scheme.{0}}
    (x : T ⟶ (V ⨿ ∐ fun _ : Mixed s => U)) (g h : T ⟶ G) (hxg : x ≫ coneP pU pV s = g ≫ pG)
    (hgh : g ≫ pG = h ≫ pG) :
    pullback.lift (pullback.lift x g hxg ≫ coneActCompl pU pV pG aU aV s) h
        (by rw [Category.assoc, coneActCompl_p pG aU aV haU haV, pullback.lift_fst_assoc, hxg,
          hgh]) ≫ coneActCompl pU pV pG aU aV s =
      pullback.lift x (pullback.lift g h hgh ≫ μ)
        (by rw [Category.assoc, hμ, pullback.lift_fst_assoc, hxg]) ≫
        coneActCompl pU pV pG aU aV s := by
  apply (cancel_mono (coprod.inr : _ ⟶ B ⨿ (V ⨿ ∐ fun _ : Mixed s => U))).mp
  have e1 : (pullback.lift x g hxg ≫ coneActCompl pU pV pG aU aV s) ≫ coprod.inr =
      pullback.lift (x ≫ coprod.inr) g (by
        rw [Category.assoc, inr_coneStrApp]; exact hxg) ≫ coneAct pU pV pG aU aV s :=
    (Category.assoc _ _ _).trans (coneActCompl_inr pG aU aV hf _ _ _)
  refine (Category.assoc _ _ _).trans ((coneActCompl_inr pG aU aV hf _ h _).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (coneActCompl_inr pG aU aV hf x _ _)).symm
  rw [SplitSimplicial.liftEqG e1 rfl]
  exact coneAct_assoc _ _ _ _ _ μ hμ haV haU (fun x g h hxg hgh => hUa x g h hxg hgh)
    (fun x g h hxg hgh => hVa x g h hxg hgh) _ g h _ hgh

include hf haU haV hfa hU1 hV1 hUa hVa in
/-- Compatible right actions on `U` and
`V` over `B` give a right action on the complements of `C(f)`, compatible with all operators. -/
noncomputable def coneSplitAct : SplitSimplicial.SplitAct (coneSplit pU pV f hf) e μ he hμ where
  a s := coneActCompl pU pV pG aU aV s
  a_p s := coneActCompl_p pG aU aV haU haV s
  natural {r s} α := by
    erw [actFull_coneActCompl pG aU aV r hf, actFull_coneActCompl pG aU aV s hf]
    exact coneAct_natural pU pV f pG aU aV hf haU hfa α
  unit s T x := coneActCompl_unit pG aU aV hf he hU1 hV1 s x
  assoc s T x g h hxg hgh := coneActCompl_assoc pG aU aV hf haU haV hμ hUa hVa s x g h hxg hgh

end generic

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- The right action of `G_1` on the complements
of `D^1`, by multiplication on the affine and punctured summands. -/
noncomputable def DAct1 : SplitSimplicial.SplitAct (sphereSplitD B 1) (glE B 1) (glM B 1)
    glE_str glM_str :=
  coneSplitAct (glStr B 1) (actU B 1) (actA B 1) rfl actU_over actA_over
    (actU_ι (B := B) (n := 1)).symm glE_str glM_str (fun x => actU_unit x) (fun x => actA_unit x)
    (fun x g h hxg hgh => actU_mul x g h hxg hgh) (fun x g h hxg hgh => actA_mul x g h hxg hgh)

/-- The trivial action of `G_1` on the pole `B` of `S = C(U_1 ⟶ B)`. -/
noncomputable abbrev triv1 : pullback (𝟙 B) (glStr B 1) ⟶ B := pullback.fst _ _

/-- The right action of `G_1` on the complements
of `S`, by multiplication on the punctured summands and trivially on the pole. -/
noncomputable def SAct : SplitSimplicial.SplitAct (sphereSplitS B) (glE B 1) (glM B 1)
    glE_str glM_str :=
  coneSplitAct (glStr B 1) (actU B 1) (triv1 B) (Category.comp_id _) actU_over rfl
    (by
      rw [pbMap_fst]
      exact actU_over.symm)
    glE_str glM_str (fun x => actU_unit x) (fun x => pullback.lift_fst _ _ _)
    (fun x g h hxg hgh => actU_mul x g h hxg hgh)
    (fun x g h hxg hgh => by
      rw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst])

end StableAdams.AlgebraicPermutativeCategories
