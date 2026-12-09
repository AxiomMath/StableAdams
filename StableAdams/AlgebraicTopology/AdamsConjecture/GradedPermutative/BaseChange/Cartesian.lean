module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.ActionNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Action
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change preserves the fixed-index models and the rigid diagonal nerves

A map `f : (Over.map b) Y' ⟶ Y` in `Over B` over a change of
base `b : B' ⟶ B` is *cartesian* (`BCCart f`) when composing with `f` is a bijection
`(W ⟶ Y') ≃ ((Over.map b) W ⟶ Y)` for every `W` over `B'`; this is equivalent to the square
`f.left, Y'.hom, Y.hom, b` being a pullback square (`bcCart_iff`). Cartesian maps are stable under
binary and ordered finite products and under products with finite powers (the nerve objects),
computed by the universal properties. Hence for a map `β : P' ⟶ P` over `b` whose factor squares are
pullbacks, the maps `OISbc`, `KIbc`, `nerveBC`, `diagBC` are pullback squares over `b`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B}

/-- A map over `b` is **cartesian** if composition with it identifies `W`-points of the source with
`(Over.map b) W`-points of the target. -/
def BCCart {Y' : Over B'} {Y : Over B} (f : (Over.map b).obj Y' ⟶ Y) : Prop :=
  ∀ W : Over B', Function.Bijective fun g : W ⟶ Y' => (Over.map b).map g ≫ f

/-- Cartesian maps over `b` are exactly the pullback squares over `b`. -/
theorem bcCart_iff {Y' : Over B'} {Y : Over B} (f : (Over.map b).obj Y' ⟶ Y) :
    BCCart f ↔ IsPullback f.left Y'.hom Y.hom b := by
  constructor
  · intro hf
    have w : CommSq f.left Y'.hom Y.hom b := ⟨Over.w f⟩
    have key : ∀ s : PullbackCone Y.hom b, ∃ g : Over.mk s.snd ⟶ Y',
        (Over.map b).map g ≫ f = (Over.homMk s.fst (by simp [s.condition]) :
          (Over.map b).obj (Over.mk s.snd) ⟶ Y) := fun s => (hf (Over.mk s.snd)).2 _
    refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ (fun s => (key s).choose.left) ?_ ?_ ?_)
    · intro s
      have h := congrArg CommaMorphism.left (key s).choose_spec
      simpa only [Over.comp_left, Over.map_map_left, Over.homMk_left] using h
    · intro s
      exact Over.w (key s).choose
    · intro s m h1 h2
      have e : (Over.homMk m h2 : Over.mk s.snd ⟶ Y') = (key s).choose := (hf (Over.mk s.snd)).1 (by
        refine (Over.OverMorphism.ext ?_).trans (key s).choose_spec.symm
        simpa only [Over.comp_left, Over.map_map_left, Over.homMk_left] using h1)
      exact congrArg CommaMorphism.left e
  · intro h W
    constructor
    · intro g₁ g₂ e
      have e' := congrArg CommaMorphism.left e
      simp only [Over.comp_left, Over.map_map_left] at e'
      exact Over.OverMorphism.ext (h.hom_ext e' ((Over.w g₁).trans (Over.w g₂).symm))
    · intro k
      refine ⟨Over.homMk (h.lift k.left W.hom (by simp)) (h.lift_snd _ _ _), ?_⟩
      ext
      simp

lemma BCCart.isPullback {Y' : Over B'} {Y : Over B} {f : (Over.map b).obj Y' ⟶ Y} (hf : BCCart f) :
    IsPullback f.left Y'.hom Y.hom b := (bcCart_iff f).1 hf

lemma BCCart.of_isPullback {Y' : Over B'} {Y : Over B} {f : (Over.map b).obj Y' ⟶ Y}
    (hf : IsPullback f.left Y'.hom Y.hom b) : BCCart f := (bcCart_iff f).2 hf

/-- Binary products of cartesian maps are cartesian. -/
theorem BCCart.tensor {X' Y' : Over B'} {X Y : Over B} {fX : (Over.map b).obj X' ⟶ X}
    {fY : (Over.map b).obj Y' ⟶ Y} (hX : BCCart fX) (hY : BCCart fY) (f : (Over.map b).obj (X' ⊗ Y') ⟶ X ⊗ Y)
    (h1 : f ≫ fst X Y = (Over.map b).map (fst X' Y') ≫ fX)
    (h2 : f ≫ snd X Y = (Over.map b).map (snd X' Y') ≫ fY) : BCCart f := by
  intro W
  constructor
  · intro g₁ g₂ e
    have e : (Over.map b).map g₁ ≫ f = (Over.map b).map g₂ ≫ f := e
    apply CartesianMonoidalCategory.hom_ext
    · apply (hX W).1
      show (Over.map b).map (g₁ ≫ fst _ _) ≫ fX = (Over.map b).map (g₂ ≫ fst _ _) ≫ fX
      simp only [Functor.map_comp, Category.assoc, ← h1]
      rw [reassoc_of% e]
    · apply (hY W).1
      show (Over.map b).map (g₁ ≫ snd _ _) ≫ fY = (Over.map b).map (g₂ ≫ snd _ _) ≫ fY
      simp only [Functor.map_comp, Category.assoc, ← h2]
      rw [reassoc_of% e]
  · intro k
    obtain ⟨gX, hgX⟩ := (hX W).2 (k ≫ fst X Y)
    obtain ⟨gY, hgY⟩ := (hY W).2 (k ≫ snd X Y)
    refine ⟨lift gX gY, ?_⟩
    show (Over.map b).map (lift gX gY) ≫ f = k
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, h1, ← Functor.map_comp_assoc, lift_fst]; exact hgX
    · rw [Category.assoc, h2, ← Functor.map_comp_assoc, lift_snd]; exact hgY

/-- Ordered finite products of cartesian maps are cartesian. -/
theorem BCCart.finProd {n : ℕ} {F' : Fin n → Over B'} {F : Fin n → Over B}
    {φ : ∀ k, (Over.map b).obj (F' k) ⟶ F k} (hφ : ∀ k, BCCart (φ k))
    (f : (Over.map b).obj (StableAdams.AlgebraicPermutativeCategories.finProd n F') ⟶ StableAdams.AlgebraicPermutativeCategories.finProd n F)
    (hf : ∀ k, f ≫ finπ F k = (Over.map b).map (finπ F' k) ≫ φ k) : BCCart f := by
  intro W
  constructor
  · intro g₁ g₂ e
    have e : (Over.map b).map g₁ ≫ f = (Over.map b).map g₂ ≫ f := e
    refine finProd_ext F' fun k => (hφ k W).1 ?_
    show (Over.map b).map (g₁ ≫ finπ F' k) ≫ φ k = (Over.map b).map (g₂ ≫ finπ F' k) ≫ φ k
    simp only [Functor.map_comp, Category.assoc, ← hf]
    rw [reassoc_of% e]
  · intro k
    choose g hg using fun j => (hφ j W).2 (k ≫ finπ F j)
    refine ⟨finLift F' g, ?_⟩
    show (Over.map b).map (finLift F' g) ≫ f = k
    refine finProd_ext F fun j => ?_
    rw [Category.assoc, hf, ← Functor.map_comp_assoc, finLift_π]; exact hg j

/-- Products with finite powers (the nerve objects) of cartesian maps are cartesian. -/
theorem BCCart.nerve {X' G' : Over B'} {X G : Over B} {fX : (Over.map b).obj X' ⟶ X}
    {fG : (Over.map b).obj G' ⟶ G} (hX : BCCart fX) (hG : BCCart fG) {r : ℕ}
    (f : (Over.map b).obj (nerveObj X' G' r) ⟶ nerveObj X G r)
    (h1 : f ≫ fst _ _ = (Over.map b).map (fst _ _) ≫ fX)
    (h2 : ∀ k, f ≫ snd _ _ ≫ Pi.π _ k = (Over.map b).map (snd _ _ ≫ Pi.π _ k) ≫ fG) : BCCart f := by
  intro W
  constructor
  · intro g₁ g₂ e
    have e : (Over.map b).map g₁ ≫ f = (Over.map b).map g₂ ≫ f := e
    apply CartesianMonoidalCategory.hom_ext
    · apply (hX W).1
      show (Over.map b).map (g₁ ≫ fst _ _) ≫ fX = (Over.map b).map (g₂ ≫ fst _ _) ≫ fX
      simp only [Functor.map_comp, Category.assoc, ← h1]
      rw [reassoc_of% e]
    · refine Pi.hom_ext _ _ fun k => ?_
      simp only [Category.assoc]
      apply (hG W).1
      show (Over.map b).map (g₁ ≫ snd _ _ ≫ Pi.π _ k) ≫ fG = (Over.map b).map (g₂ ≫ snd _ _ ≫ Pi.π _ k) ≫ fG
      rw [Functor.map_comp_assoc, Functor.map_comp_assoc (g := snd _ _ ≫ Pi.π _ k), ← h2, reassoc_of% e]
  · intro k
    obtain ⟨gX, hgX⟩ := (hX W).2 (k ≫ fst _ _)
    choose g hg using fun j => (hG W).2 (k ≫ snd _ _ ≫ Pi.π _ j)
    refine ⟨lift gX (Pi.lift g), ?_⟩
    show (Over.map b).map (lift gX (Pi.lift g)) ≫ f = k
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, h1, ← Functor.map_comp_assoc, lift_fst]; exact hgX
    · refine Pi.hom_ext _ _ fun j => ?_
      rw [Category.assoc, Category.assoc, h2, ← Functor.map_comp_assoc, lift_snd_assoc, Pi.lift_comp_π]
      simpa only [Category.assoc] using hg j

/-! ### The model and nerve maps of a cartesian map of graded permutative categories -/

variable {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)} (β : BCHom b P' P)
  (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom b)
  (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom b)
  {n : ℕ} (I : Fin n → ℕ)

include hX in
lemma XISbc_cart (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : BCCart (XISbc β I s S) :=
  BCCart.finProd (fun _ => BCCart.of_isPullback (hX _ s)) _ fun _ => finLift_π _ _ _

include hG in
lemma HIbc_cart : BCCart (HIbc β I) :=
  BCCart.finProd (fun _ => BCCart.of_isPullback (hG _)) _ fun _ => finLift_π _ _ _

include hG in
lemma GIbc_cart : BCCart (GIbc β I) :=
  BCCart.finProd (fun _ => BCCart.of_isPullback (hG _)) _ fun _ => finLift_π _ _ _

include hX hG in
lemma OISbc_cart (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : BCCart (OISbc β I s S) :=
  BCCart.tensor (XISbc_cart β hX I s S) (HIbc_cart β hG I) _ (lift_fst _ _) (lift_snd _ _)

include hG in
lemma KIbc_cart : BCCart (KIbc β I) :=
  BCCart.tensor (GIbc_cart β hG I) (HIbc_cart β hG I) _ (lift_fst _ _) (lift_snd _ _)

include hX hG in
lemma nerveBC_cart (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) (r : ℕ) : BCCart (nerveBC β I S s r) :=
  BCCart.nerve (OISbc_cart β hX hG I s S) (KIbc_cart β hG I) _ (nerveBC_fst β I S s r)
    (nerveBC_π β I S s r)

include hX hG in
/-- Base change along `b` identifies the nerve
schemes `O_{I,S} × K_I^r`. -/
theorem nerveBC_isPullback (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    IsPullback (nerveBC β I S s r).left (nerveObj (P'.OIS I s S) (P'.KI I) r).hom
      (nerveObj (P.OIS I s S) (P.KI I) r).hom b :=
  (nerveBC_cart β hX hG I S s r).isPullback

include hX hG in
/-- **Base change along `b` identifies every
degree of the full and rigid diagonal action nerves**: the square of `diagBC` is a pullback square. -/
theorem diagBC_isPullback (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    IsPullback (diagBC β I S s).left ((rigN P' I S).obj s).hom ((rigN P I S).obj s).hom b :=
  nerveBC_isPullback β hX hG I S s s.unop.len

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
