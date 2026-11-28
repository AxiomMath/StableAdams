module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.ActionNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Action
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composites of changes of base on the models and the diagonal nerves

For maps `β₁ : P'' ⟶ P'` over `b₁ : B'' ⟶ B'`, `β₂ : P' ⟶ P` over `b₂ : B' ⟶ B` and `β₃ : P'' ⟶ P`
over `b₃ = b₁ ≫ b₂` whose factors compose on underlying schemes, the induced maps of models, nerves
and diagonal nerves compose on underlying schemes. This generalizes the single-base laws
`OISbc_left_comp`, `nerveBC_left_comp` (`EtGamma/GaloisGamma.lean`) to three different bases.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

section trans

variable {B B' B'' : Scheme.{0}} {P'' : GradedPermCat (Over B'')} {P' : GradedPermCat (Over B')}
  {P : GradedPermCat (Over B)} {b₁ : B'' ⟶ B'} {b₂ : B' ⟶ B} {b₃ : B'' ⟶ B}
  (β₁ : BCHom b₁ P'' P') (β₂ : BCHom b₂ P' P) (β₃ : BCHom b₃ P'' P) (hb : b₃ = b₁ ≫ b₂)
  (hX : ∀ i s, (β₃.φX i s).left = (β₁.φX i s).left ≫ (β₂.φX i s).left)
  (hG : ∀ i, (β₃.φG i).left = (β₁.φG i).left ≫ (β₂.φG i).left)
  {n : ℕ} (I : Fin n → ℕ)

/-- A composite of underlying maps over `b₁` and `b₂` as a map over `b₃ = b₁ ≫ b₂`. -/
noncomputable def compOverTrans {Y'' : Over B''} {Y' : Over B'} {Y : Over B}
    (f₁ : (Over.map b₁).obj Y'' ⟶ Y') (f₂ : (Over.map b₂).obj Y' ⟶ Y) : (Over.map b₃).obj Y'' ⟶ Y :=
  Over.homMk (f₁.left ≫ f₂.left) (by
    have h1 : f₁.left ≫ Y'.hom = Y''.hom ≫ b₁ := Over.w f₁
    have h2 : f₂.left ≫ Y.hom = Y'.hom ≫ b₂ := Over.w f₂
    show (f₁.left ≫ f₂.left) ≫ Y.hom = Y''.hom ≫ b₃
    rw [Category.assoc, h2, ← Category.assoc, h1, hb, Category.assoc])

lemma compOverTrans_left {Y'' : Over B''} {Y' : Over B'} {Y : Over B}
    (f₁ : (Over.map b₁).obj Y'' ⟶ Y') (f₂ : (Over.map b₂).obj Y' ⟶ Y) :
    (compOverTrans hb f₁ f₂).left = f₁.left ≫ f₂.left := rfl

/-- Composite laws from projections across three objects. -/
lemma comp_law_trans {X'' X' X Y'' Y' Y : Scheme.{0}} {u₁ : X'' ⟶ X'} {u₂ : X' ⟶ X} {u₃ : X'' ⟶ X}
    {p'' : X'' ⟶ Y''} {p' : X' ⟶ Y'} {p : X ⟶ Y} {q₁ : Y'' ⟶ Y'} {q₂ : Y' ⟶ Y} {q₃ : Y'' ⟶ Y}
    (e₁ : u₁ ≫ p' = p'' ≫ q₁) (e₂ : u₂ ≫ p = p' ≫ q₂) (e₃ : u₃ ≫ p = p'' ≫ q₃) (h : q₃ = q₁ ≫ q₂) :
    u₃ ≫ p = (u₁ ≫ u₂) ≫ p := by
  rw [e₃, h, ← Category.assoc, ← e₁, Category.assoc, ← e₂, Category.assoc]

lemma HIbc_left_finπ {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (k) :
    (HIbc β I).left ≫ (finπ (fun k => Q.G (muI I (compEnum n k).1)) k).left =
      (finπ (fun k => Q'.G (muI I (compEnum n k).1)) k).left ≫ (β.φG _).left := by
  have h := congrArg Over.Hom.left (HIbc_finπ β (I := I) k)
  simpa only [Over.comp_left, Over.map_map_left] using h

lemma GIbc_left_finπ {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (k) :
    (GIbc β I).left ≫ (finπ (fun t => Q.G (I t)) k).left =
      (finπ (fun t => Q'.G (I t)) k).left ≫ (β.φG _).left := by
  have h := congrArg Over.Hom.left (GIbc_finπ β (I := I) k)
  simpa only [Over.comp_left, Over.map_map_left] using h

include hb hG in
lemma HIbc_left_trans : (HIbc β₃ I).left = (HIbc β₁ I).left ≫ (HIbc β₂ I).left := by
  have : HIbc β₃ I = compOverTrans hb (HIbc β₁ I) (HIbc β₂ I) :=
    finProd_ext _ fun k => Over.OverMorphism.ext (by
      simpa only [Over.comp_left, compOverTrans_left] using
        comp_law_trans (HIbc_left_finπ I β₁ k) (HIbc_left_finπ I β₂ k) (HIbc_left_finπ I β₃ k) (hG _))
  exact congrArg CommaMorphism.left this

include hb hG in
lemma GIbc_left_trans : (GIbc β₃ I).left = (GIbc β₁ I).left ≫ (GIbc β₂ I).left := by
  have : GIbc β₃ I = compOverTrans hb (GIbc β₁ I) (GIbc β₂ I) :=
    finProd_ext _ fun k => Over.OverMorphism.ext (by
      simpa only [Over.comp_left, compOverTrans_left] using
        comp_law_trans (GIbc_left_finπ I β₁ k) (GIbc_left_finπ I β₂ k) (GIbc_left_finπ I β₃ k) (hG _))
  exact congrArg CommaMorphism.left this

lemma OISbc_left_xc {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) (k) :
    (OISbc β I s S).left ≫ (Q.xc I s S k).left = (Q'.xc I s S k).left ≫ (β.φX _ s).left := by
  have h := congrArg Over.Hom.left (OISbc_xc β (I := I) (s := s) k)
  simpa only [Over.comp_left, Over.map_map_left] using h

lemma OISbc_left_cc {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (OISbc β I s S).left ≫ (Q.cc I s S).left = (Q'.cc I s S).left ≫ (HIbc β I).left := by
  have h := congrArg Over.Hom.left (OISbc_cc β (I := I) (s := s) (S := S))
  simpa only [Over.comp_left, Over.map_map_left] using h

include hb hX hG in
/-- The object model maps compose across changes of
base. -/
lemma OISbc_left_trans (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (OISbc β₃ I s S).left = (OISbc β₁ I s S).left ≫ (OISbc β₂ I s S).left := by
  have : OISbc β₃ I s S = compOverTrans hb (OISbc β₁ I s S) (OISbc β₂ I s S) := by
    refine P.OIS_ext I (fun k => Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · simpa only [Over.comp_left, compOverTrans_left] using
        comp_law_trans (OISbc_left_xc I β₁ s S k) (OISbc_left_xc I β₂ s S k) (OISbc_left_xc I β₃ s S k)
          (hX _ _)
    · simpa only [Over.comp_left, compOverTrans_left] using
        comp_law_trans (OISbc_left_cc I β₁ s S) (OISbc_left_cc I β₂ s S) (OISbc_left_cc I β₃ s S)
          (HIbc_left_trans β₁ β₂ β₃ hb hG I)
  exact congrArg CommaMorphism.left this

lemma KIbc_left_fst {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) :
    (KIbc β I).left ≫ (fst (Q.GI I) (Q.HI I)).left = (fst (Q'.GI I) (Q'.HI I)).left ≫ (GIbc β I).left := by
  have h := congrArg Over.Hom.left
    (lift_fst ((Over.map c).map (fst _ _) ≫ GIbc β I) ((Over.map c).map (snd _ _) ≫ HIbc β I))
  simpa only [KIbc, Over.comp_left, Over.map_map_left] using h

lemma KIbc_left_snd {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) :
    (KIbc β I).left ≫ (snd (Q.GI I) (Q.HI I)).left = (snd (Q'.GI I) (Q'.HI I)).left ≫ (HIbc β I).left := by
  have h := congrArg Over.Hom.left
    (lift_snd ((Over.map c).map (fst _ _) ≫ GIbc β I) ((Over.map c).map (snd _ _) ≫ HIbc β I))
  simpa only [KIbc, Over.comp_left, Over.map_map_left] using h

include hb hG in
/-- The label maps compose across changes of base. -/
lemma KIbc_left_trans : (KIbc β₃ I).left = (KIbc β₁ I).left ≫ (KIbc β₂ I).left := by
  have : KIbc β₃ I = compOverTrans hb (KIbc β₁ I) (KIbc β₂ I) :=
    CartesianMonoidalCategory.hom_ext _ _
      (Over.OverMorphism.ext (by
        simpa only [Over.comp_left, compOverTrans_left] using
          comp_law_trans (KIbc_left_fst I β₁) (KIbc_left_fst I β₂) (KIbc_left_fst I β₃)
            (GIbc_left_trans β₁ β₂ β₃ hb hG I)))
      (Over.OverMorphism.ext (by
        simpa only [Over.comp_left, compOverTrans_left] using
          comp_law_trans (KIbc_left_snd I β₁) (KIbc_left_snd I β₂) (KIbc_left_snd I β₃)
            (HIbc_left_trans β₁ β₂ β₃ hb hG I)))
  exact congrArg CommaMorphism.left this

variable (S : Finset (Fin n))

lemma nerveBC_left_fst {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    (nerveBC β I S s r).left ≫ (fst (Q.OIS I s S) (∏ᶜ fun _ : Fin r => Q.KI I)).left =
      (fst (Q'.OIS I s S) (∏ᶜ fun _ : Fin r => Q'.KI I)).left ≫ (OISbc β I s S).left := by
  have h := congrArg Over.Hom.left (nerveBC_fst β I S s r)
  simpa only [Over.comp_left, Over.map_map_left] using h

lemma nerveBC_left_π {C C' : Scheme.{0}} {c : C' ⟶ C} {Q' : GradedPermCat (Over C')}
    {Q : GradedPermCat (Over C)} (β : BCHom c Q' Q) (s : SimplexCategoryᵒᵖ) (r : ℕ) (k : Fin r) :
    (nerveBC β I S s r).left ≫ (snd (Q.OIS I s S) (∏ᶜ fun _ : Fin r => Q.KI I) ≫ Pi.π _ k).left =
      (snd (Q'.OIS I s S) (∏ᶜ fun _ : Fin r => Q'.KI I) ≫ Pi.π _ k).left ≫ (KIbc β I).left := by
  have h := congrArg Over.Hom.left (nerveBC_π β I S s r k)
  simp only [Over.comp_left, Over.map_map_left] at h
  simpa only [Over.comp_left, Category.assoc] using h

include hb hX hG in
/-- The nerve maps compose across changes of base. -/
lemma nerveBC_left_trans (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    (nerveBC β₃ I S s r).left = (nerveBC β₁ I S s r).left ≫ (nerveBC β₂ I S s r).left := by
  have : nerveBC β₃ I S s r = compOverTrans hb (nerveBC β₁ I S s r) (nerveBC β₂ I S s r) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext ?_) (Pi.hom_ext _ _ fun k => ?_)
    · simpa only [Over.comp_left, compOverTrans_left] using
        comp_law_trans (nerveBC_left_fst I S β₁ s r) (nerveBC_left_fst I S β₂ s r)
          (nerveBC_left_fst I S β₃ s r) (OISbc_left_trans β₁ β₂ β₃ hb hX hG I s S)
    · have := comp_law_trans (nerveBC_left_π I S β₁ s r k) (nerveBC_left_π I S β₂ s r k)
        (nerveBC_left_π I S β₃ s r k) (KIbc_left_trans β₁ β₂ β₃ hb hG I)
      exact Over.OverMorphism.ext (by
        simpa only [Over.comp_left, Category.assoc, compOverTrans_left] using this)
  exact congrArg CommaMorphism.left this

include hb hX hG in
/-- **The diagonal-nerve maps compose across changes
of base**, on underlying schemes. -/
theorem diagBC_left_trans (s : SimplexCategoryᵒᵖ) :
    (diagBC β₃ I S s).left = (diagBC β₁ I S s).left ≫ (diagBC β₂ I S s).left :=
  nerveBC_left_trans β₁ β₂ β₃ hb hX hG I S s s.unop.len

end trans

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
