module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.ActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois structures on graded permutative categories over `Spec ℂ`

A **Galois structure** on a graded permutative category `P` over `Spec ℂ` is a family of maps
`β ρ : P ⟶ P` over `Spec ρ` (`BCHom (galSpec ρ) P P`) whose underlying scheme maps satisfy
`β 1 = 1` and `β (ρ σ) = β ρ ≫ β σ` (the order of the strict right action `galAct`). For a
system defined over `ℤ` these are the base changes of the identity along `Spec ρ`.

* `GaloisLaws β`: these two laws, stated on the underlying scheme maps of the object and group
  components `φX`, `φG` of `β`;
* `HIbc_left_comp`, `GIbc_left_comp`, `OISbc_left_comp`, `KIbc_left_comp`, `nerveBC_left_comp`: if
  the underlying maps of the components of `β₃` are the composites of those of `β₁` and `β₂`, so
  are the underlying maps of the induced maps on the label, object and nerve schemes; the
  `_left_id` lemmas are the corresponding identity laws;
* `etM f`: `ét_C` of a map `f` of the locally-finite-type domain `EtDom`; `etE0L_map`: `etE0L` of
  a `ℂ`-linear map `f` is `Map(K, ét_C(f))`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

/-! ### Underlying-scheme identities of the induced maps -/

section left

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {b₁ b₂ b₃ : B ⟶ B}
  (β₁ : BCHom b₁ P P) (β₂ : BCHom b₂ P P) (β₃ : BCHom b₃ P P) (hb : b₃ = b₁ ≫ b₂)
  (hX : ∀ i s, (β₃.φX i s).left = (β₁.φX i s).left ≫ (β₂.φX i s).left)
  (hG : ∀ i, (β₃.φG i).left = (β₁.φG i).left ≫ (β₂.φG i).left)
  {n : ℕ} (I : Fin n → ℕ)

/-- A composite of underlying maps as a map over `b₃`. -/
noncomputable def compOver {Y : Over B} (f₁ : (Over.map b₁).obj Y ⟶ Y) (f₂ : (Over.map b₂).obj Y ⟶ Y) :
    (Over.map b₃).obj Y ⟶ Y :=
  Over.homMk (f₁.left ≫ f₂.left) (by
    have h1 : f₁.left ≫ Y.hom = Y.hom ≫ b₁ := Over.w f₁
    have h2 : f₂.left ≫ Y.hom = Y.hom ≫ b₂ := Over.w f₂
    show (f₁.left ≫ f₂.left) ≫ Y.hom = Y.hom ≫ b₃
    rw [Category.assoc, h2, ← Category.assoc, h1, hb, Category.assoc])

lemma compOver_left {Y : Over B} (f₁ : (Over.map b₁).obj Y ⟶ Y) (f₂ : (Over.map b₂).obj Y ⟶ Y) :
    (compOver hb f₁ f₂).left = f₁.left ≫ f₂.left := rfl

/-- Composite laws from projections: a generic three-step calculation. -/
lemma comp_law {X Y : Scheme.{0}} {u₁ u₂ u₃ : X ⟶ X} {p : X ⟶ Y} {q₁ q₂ q₃ : Y ⟶ Y}
    (e₁ : u₁ ≫ p = p ≫ q₁) (e₂ : u₂ ≫ p = p ≫ q₂) (e₃ : u₃ ≫ p = p ≫ q₃) (h : q₃ = q₁ ≫ q₂) :
    u₃ ≫ p = (u₁ ≫ u₂) ≫ p := by
  rw [e₃, h, ← Category.assoc, ← e₁, Category.assoc, ← e₂, Category.assoc]

include hb hG in
lemma HIbc_left_comp : (HIbc β₃ I).left = (HIbc β₁ I).left ≫ (HIbc β₂ I).left := by
  let F : Fin (Fintype.card (CompSub n)) → Over B := fun k => P.G (muI I (compEnum n k).1)

  have key : ∀ k, (HIbc β₃ I).left ≫ (finπ F k).left = ((HIbc β₁ I).left ≫ (HIbc β₂ I).left) ≫ (finπ F k).left := by
    intro k
    have e3 : (HIbc β₃ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₃.φG _).left := by
      have h := congrArg Over.Hom.left (HIbc_finπ β₃ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e2 : (HIbc β₂ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₂.φG _).left := by
      have h := congrArg Over.Hom.left (HIbc_finπ β₂ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e1 : (HIbc β₁ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₁.φG _).left := by
      have h := congrArg Over.Hom.left (HIbc_finπ β₁ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    exact comp_law e1 e2 e3 (hG _)
  have : HIbc β₃ I = compOver hb (HIbc β₁ I) (HIbc β₂ I) :=
    finProd_ext F fun k => Over.OverMorphism.ext (key k)
  exact congrArg CommaMorphism.left this

include hb hG in
lemma GIbc_left_comp : (GIbc β₃ I).left = (GIbc β₁ I).left ≫ (GIbc β₂ I).left := by
  let F : Fin n → Over B := fun t => P.G (I t)
  have key : ∀ k, (GIbc β₃ I).left ≫ (finπ F k).left = ((GIbc β₁ I).left ≫ (GIbc β₂ I).left) ≫ (finπ F k).left := by
    intro k
    have e3 : (GIbc β₃ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₃.φG _).left := by
      have h := congrArg Over.Hom.left (GIbc_finπ β₃ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e2 : (GIbc β₂ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₂.φG _).left := by
      have h := congrArg Over.Hom.left (GIbc_finπ β₂ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e1 : (GIbc β₁ I).left ≫ (finπ F k).left = (finπ F k).left ≫ (β₁.φG _).left := by
      have h := congrArg Over.Hom.left (GIbc_finπ β₁ (I := I) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    exact comp_law e1 e2 e3 (hG _)
  have : GIbc β₃ I = compOver hb (GIbc β₁ I) (GIbc β₂ I) :=
    finProd_ext F fun k => Over.OverMorphism.ext (key k)
  exact congrArg CommaMorphism.left this

include hb hX hG in
lemma OISbc_left_comp (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (OISbc β₃ I s S).left = (OISbc β₁ I s S).left ≫ (OISbc β₂ I s S).left := by
  have hx : ∀ k, (OISbc β₃ I s S).left ≫ (P.xc I s S k).left =
      ((OISbc β₁ I s S).left ≫ (OISbc β₂ I s S).left) ≫ (P.xc I s S k).left := by
    intro k
    have e3 : (OISbc β₃ I s S).left ≫ (P.xc I s S k).left = (P.xc I s S k).left ≫ (β₃.φX _ s).left := by
      have h := congrArg Over.Hom.left (OISbc_xc β₃ (I := I) (s := s) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e2 : (OISbc β₂ I s S).left ≫ (P.xc I s S k).left = (P.xc I s S k).left ≫ (β₂.φX _ s).left := by
      have h := congrArg Over.Hom.left (OISbc_xc β₂ (I := I) (s := s) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e1 : (OISbc β₁ I s S).left ≫ (P.xc I s S k).left = (P.xc I s S k).left ≫ (β₁.φX _ s).left := by
      have h := congrArg Over.Hom.left (OISbc_xc β₁ (I := I) (s := s) k)
      simpa only [Over.comp_left, Over.map_map_left] using h
    exact comp_law e1 e2 e3 (hX _ _)
  have hc : (OISbc β₃ I s S).left ≫ (P.cc I s S).left =
      ((OISbc β₁ I s S).left ≫ (OISbc β₂ I s S).left) ≫ (P.cc I s S).left := by
    have e3 : (OISbc β₃ I s S).left ≫ (P.cc I s S).left = (P.cc I s S).left ≫ (HIbc β₃ I).left := by
      have h := congrArg Over.Hom.left (OISbc_cc β₃ (I := I) (s := s) (S := S))
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e2 : (OISbc β₂ I s S).left ≫ (P.cc I s S).left = (P.cc I s S).left ≫ (HIbc β₂ I).left := by
      have h := congrArg Over.Hom.left (OISbc_cc β₂ (I := I) (s := s) (S := S))
      simpa only [Over.comp_left, Over.map_map_left] using h
    have e1 : (OISbc β₁ I s S).left ≫ (P.cc I s S).left = (P.cc I s S).left ≫ (HIbc β₁ I).left := by
      have h := congrArg Over.Hom.left (OISbc_cc β₁ (I := I) (s := s) (S := S))
      simpa only [Over.comp_left, Over.map_map_left] using h
    exact comp_law e1 e2 e3 (HIbc_left_comp β₁ β₂ β₃ hb hG I)
  have : OISbc β₃ I s S = compOver hb (OISbc β₁ I s S) (OISbc β₂ I s S) :=
    P.OIS_ext I (fun k => Over.OverMorphism.ext (hx k)) (Over.OverMorphism.ext hc)
  exact congrArg CommaMorphism.left this

include hb hG in
lemma KIbc_left_comp : (KIbc β₃ I).left = (KIbc β₁ I).left ≫ (KIbc β₂ I).left := by
  have h1 : (KIbc β₃ I).left ≫ (fst (P.GI I) (P.HI I)).left =
      ((KIbc β₁ I).left ≫ (KIbc β₂ I).left) ≫ (fst (P.GI I) (P.HI I)).left := by
    have e : ∀ {b : B ⟶ B} (β : BCHom b P P), (KIbc β I).left ≫ (fst (P.GI I) (P.HI I)).left =
        (fst (P.GI I) (P.HI I)).left ≫ (GIbc β I).left := fun β => by
      have h := congrArg Over.Hom.left (lift_fst ((Over.map _).map (fst _ _) ≫ GIbc β I) ((Over.map _).map (snd _ _) ≫ HIbc β I))
      simpa only [KIbc, Over.comp_left, Over.map_map_left] using h
    exact comp_law (e β₁) (e β₂) (e β₃) (GIbc_left_comp β₁ β₂ β₃ hb hG I)
  have h2 : (KIbc β₃ I).left ≫ (snd (P.GI I) (P.HI I)).left =
      ((KIbc β₁ I).left ≫ (KIbc β₂ I).left) ≫ (snd (P.GI I) (P.HI I)).left := by
    have e : ∀ {b : B ⟶ B} (β : BCHom b P P), (KIbc β I).left ≫ (snd (P.GI I) (P.HI I)).left =
        (snd (P.GI I) (P.HI I)).left ≫ (HIbc β I).left := fun β => by
      have h := congrArg Over.Hom.left (lift_snd ((Over.map _).map (fst _ _) ≫ GIbc β I) ((Over.map _).map (snd _ _) ≫ HIbc β I))
      simpa only [KIbc, Over.comp_left, Over.map_map_left] using h
    exact comp_law (e β₁) (e β₂) (e β₃) (HIbc_left_comp β₁ β₂ β₃ hb hG I)
  have : KIbc β₃ I = compOver hb (KIbc β₁ I) (KIbc β₂ I) :=
    CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext h1) (Over.OverMorphism.ext h2)
  exact congrArg CommaMorphism.left this

end left

/-! #### Identity laws -/

section idlaw

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {b : B ⟶ B} (β : BCHom b P P) (hb0 : b = 𝟙 B)
  (hX0 : ∀ i s, (β.φX i s).left = 𝟙 _) (hG0 : ∀ i, (β.φG i).left = 𝟙 _) {n : ℕ} (I : Fin n → ℕ)

/-- The identity of underlying schemes as a map over `b = 𝟙`. -/
noncomputable def idOver (Y : Over B) : (Over.map b).obj Y ⟶ Y :=
  Over.homMk (𝟙 _) (by show 𝟙 _ ≫ Y.hom = Y.hom ≫ b; rw [hb0, Category.id_comp, Category.comp_id])

lemma idOver_left (Y : Over B) : (idOver hb0 Y).left = 𝟙 _ := rfl

lemma id_law {X Y : Scheme.{0}} {u : X ⟶ X} {p : X ⟶ Y} {q : Y ⟶ Y} (e : u ≫ p = p ≫ q) (h : q = 𝟙 _) :
    u ≫ p = 𝟙 _ ≫ p := by rw [e, h, Category.id_comp, Category.comp_id]

include hb0 hG0 in
lemma HIbc_left_id : (HIbc β I).left = 𝟙 _ := by
  let F : Fin (Fintype.card (CompSub n)) → Over B := fun k => P.G (muI I (compEnum n k).1)
  have : HIbc β I = idOver hb0 (P.HI I) := finProd_ext F fun k => Over.OverMorphism.ext (by
    have h := congrArg Over.Hom.left (HIbc_finπ β (I := I) k)
    simp only [Over.comp_left, Over.map_map_left] at h
    exact id_law h (hG0 _))
  exact congrArg CommaMorphism.left this

include hb0 hG0 in
lemma GIbc_left_id : (GIbc β I).left = 𝟙 _ := by
  let F : Fin n → Over B := fun t => P.G (I t)
  have : GIbc β I = idOver hb0 (P.GI I) := finProd_ext F fun k => Over.OverMorphism.ext (by
    have h := congrArg Over.Hom.left (GIbc_finπ β (I := I) k)
    simp only [Over.comp_left, Over.map_map_left] at h
    exact id_law h (hG0 _))
  exact congrArg CommaMorphism.left this

include hb0 hX0 hG0 in
lemma OISbc_left_id (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : (OISbc β I s S).left = 𝟙 _ := by
  have : OISbc β I s S = idOver hb0 (P.OIS I s S) := by
    refine P.OIS_ext I (fun k => Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · have h := congrArg Over.Hom.left (OISbc_xc β (I := I) (s := s) k)
      simp only [Over.comp_left, Over.map_map_left] at h
      rw [Category.assoc] at h
      exact id_law h (hX0 _ _)
    · have h := congrArg Over.Hom.left (OISbc_cc β (I := I) (s := s) (S := S))
      simp only [Over.comp_left, Over.map_map_left] at h
      exact id_law h (HIbc_left_id β hb0 hG0 I)
  exact congrArg CommaMorphism.left this

include hb0 hG0 in
lemma KIbc_left_id : (KIbc β I).left = 𝟙 _ := by
  have : KIbc β I = idOver hb0 (P.KI I) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · have h := congrArg Over.Hom.left (lift_fst ((Over.map b).map (fst _ _) ≫ GIbc β I) ((Over.map b).map (snd _ _) ≫ HIbc β I))
      simp only [Over.comp_left, Over.map_map_left] at h
      exact id_law h (GIbc_left_id β hb0 hG0 I)
    · have h := congrArg Over.Hom.left (lift_snd ((Over.map b).map (fst _ _) ≫ GIbc β I) ((Over.map b).map (snd _ _) ≫ HIbc β I))
      simp only [Over.comp_left, Over.map_map_left] at h
      exact id_law h (HIbc_left_id β hb0 hG0 I)
  exact congrArg CommaMorphism.left this

end idlaw

/-! #### The nerve maps -/

section nervelaw

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)}
  (β : BCHom b P' P) {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

lemma nerveBC_fst (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    nerveBC β I S s r ≫ fst _ _ = (Over.map b).map (fst _ _) ≫ OISbc β I s S := by
  have := congrArg Prod.fst (nervePts_nerveBC β I S s (𝟙 (nerveObj (P'.OIS I s S) (P'.KI I) r)))
  simp only [nervePts, Equiv.coe_fn_mk, CategoryTheory.Functor.map_id, Category.id_comp] at this
  exact this

lemma nerveBC_π (s : SimplexCategoryᵒᵖ) (r : ℕ) (k : Fin r) :
    nerveBC β I S s r ≫ snd _ _ ≫ Pi.π _ k = (Over.map b).map (snd _ _ ≫ Pi.π _ k) ≫ KIbc β I := by
  have := congrFun (congrArg Prod.snd (nervePts_nerveBC β I S s (𝟙 (nerveObj (P'.OIS I s S) (P'.KI I) r)))) k
  simp only [nervePts, Equiv.coe_fn_mk, CategoryTheory.Functor.map_id, Category.id_comp] at this
  exact this

end nervelaw

section nervecomp

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {b₁ b₂ b₃ : B ⟶ B}
  (β₁ : BCHom b₁ P P) (β₂ : BCHom b₂ P P) (β₃ : BCHom b₃ P P) (hb : b₃ = b₁ ≫ b₂)
  (hX : ∀ i s, (β₃.φX i s).left = (β₁.φX i s).left ≫ (β₂.φX i s).left)
  (hG : ∀ i, (β₃.φG i).left = (β₁.φG i).left ≫ (β₂.φG i).left)
  {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

include hb hX hG in
lemma nerveBC_left_comp (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    (nerveBC β₃ I S s r).left = (nerveBC β₁ I S s r).left ≫ (nerveBC β₂ I S s r).left := by
  have h1 : (nerveBC β₃ I S s r).left ≫ (fst (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I)).left =
      ((nerveBC β₁ I S s r).left ≫ (nerveBC β₂ I S s r).left) ≫ (fst (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I)).left := by
    have e : ∀ {b : B ⟶ B} (β : BCHom b P P), (nerveBC β I S s r).left ≫ (fst (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I)).left =
        (fst (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I)).left ≫ (OISbc β I s S).left := fun β => by
      have h := congrArg Over.Hom.left (nerveBC_fst β I S s r)
      simpa only [Over.comp_left, Over.map_map_left] using h
    exact comp_law (e β₁) (e β₂) (e β₃) (OISbc_left_comp β₁ β₂ β₃ hb hX hG I s S)
  have h2 : ∀ k, (nerveBC β₃ I S s r).left ≫ (snd (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I) ≫ Pi.π _ k).left =
      ((nerveBC β₁ I S s r).left ≫ (nerveBC β₂ I S s r).left) ≫
        (snd (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I) ≫ Pi.π _ k).left := by
    intro k
    have e : ∀ {b : B ⟶ B} (β : BCHom b P P), (nerveBC β I S s r).left ≫
        (snd (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I) ≫ Pi.π _ k).left =
        (snd (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I) ≫ Pi.π _ k).left ≫ (KIbc β I).left := fun β => by
      have h := congrArg Over.Hom.left (nerveBC_π β I S s r k)
      simp only [Over.comp_left, Over.map_map_left] at h
      simpa only [Over.comp_left, Category.assoc] using h
    exact comp_law (e β₁) (e β₂) (e β₃) (KIbc_left_comp β₁ β₂ β₃ hb hG I)
  have : nerveBC β₃ I S s r = compOver hb (nerveBC β₁ I S s r) (nerveBC β₂ I S s r) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext h1) (Pi.hom_ext _ _ fun k => ?_)
    have := h2 k
    simp only [Over.comp_left] at this
    exact Over.OverMorphism.ext (by simpa only [Over.comp_left, Category.assoc, compOver_left] using this)
  exact congrArg CommaMorphism.left this

end nervecomp

section nerveid

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {b : B ⟶ B} (β : BCHom b P P) (hb0 : b = 𝟙 B)
  (hX0 : ∀ i s, (β.φX i s).left = 𝟙 _) (hG0 : ∀ i, (β.φG i).left = 𝟙 _) {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

include hb0 hX0 hG0 in
lemma nerveBC_left_id (s : SimplexCategoryᵒᵖ) (r : ℕ) : (nerveBC β I S s r).left = 𝟙 _ := by
  have : nerveBC β I S s r = idOver hb0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext ?_) (Pi.hom_ext _ _ fun k => ?_)
    · have h := congrArg Over.Hom.left (nerveBC_fst β I S s r)
      simp only [Over.comp_left, Over.map_map_left] at h
      exact id_law h (OISbc_left_id β hb0 hX0 hG0 I s S)
    · refine Over.OverMorphism.ext ?_
      have h := congrArg Over.Hom.left (nerveBC_π β I S s r k)
      simp only [Over.comp_left, Over.map_map_left] at h
      simp only [Over.comp_left]
      rw [← Category.assoc] at h
      have := id_law (p := (snd (P.OIS I s S) (∏ᶜ fun _ : Fin r => P.KI I)).left ≫
        (Pi.π (fun _ : Fin r => P.KI I) k).left)
        (by simpa only [Category.assoc] using h) (KIbc_left_id β hb0 hG0 I)
      exact this
  exact congrArg CommaMorphism.left this

end nerveid

end GradedPermCat

namespace EtGamma

open GradedPermCat StrictPermCat

/-- **The Galois laws** for a family of maps over `Spec ρ`. -/
def GaloisLaws {P : GradedPermCat (Over specC)} (β : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P) : Prop :=
  (∀ i s, ((β 1).φX i s).left = 𝟙 _) ∧ (∀ i, ((β 1).φG i).left = 𝟙 _) ∧
  (∀ ρ σ i s, ((β (ρ * σ)).φX i s).left = ((β ρ).φX i s).left ≫ ((β σ).φX i s).left) ∧
  (∀ ρ σ i, ((β (ρ * σ)).φG i).left = ((β ρ).φG i).left ≫ ((β σ).φG i).left)

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (β : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P)

variable {β}

/-! #### `Ét_C` on maps of the domain -/

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- The underlying scheme maps of `Ét_C` on the domain. -/
noncomputable abbrev etM {X Y : EtDom} (f : X ⟶ Y) : StableAdams.EtaleHomotopyType.etC Ω C (EtDom.U X) ⟶ StableAdams.EtaleHomotopyType.etC Ω C (EtDom.U Y) :=
  StableAdams.EtaleHomotopyType.etMap C f.hom

/-- `Ét_C` of a map of the domain is `Map(K, ét_C(f))`. -/
lemma etE0L_map {X Y : LFTSimp} (f : X ⟶ Y) :
    (etE0L Ω C).map f = (CategoryTheory.ihom (Kt Ω C)).map (etM Ω C (toDom.map f)) := rfl

variable {Q : GradedPermCat (Over specC)} (hQ : GoodFactors Q) {β' : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) Q Q}
  {F : GradedPermCat.Hom P Q}

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
