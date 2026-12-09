module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelFormula

@[expose] public section

/-!
# Day products of free symmetric sequences
-/

open CategoryTheory MonoidalCategory Limits Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk

attribute [local instance] Cardinal.fact_isRegular_aleph0

section pair

variable {ι κ : Type} (P : ι → PointedSSet.{0}) (Q : κ → PointedSSet.{0})

/-- Maps out of `(∐ P) ⊗ W` from their restrictions to the summands. -/
noncomputable def descR (W : PointedSSet.{0}) {Z : PointedSSet.{0}} (f : ∀ i, P i ⊗ W ⟶ Z) :
    (∐ P) ⊗ W ⟶ Z :=
  (β_ (∐ P) W).hom ≫ MonoidalClosed.uncurry (Sigma.desc fun i =>
    MonoidalClosed.curry ((β_ (P i) W).inv ≫ f i))

@[reassoc]
lemma ι_descR (W : PointedSSet.{0}) {Z : PointedSSet.{0}} (f : ∀ i, P i ⊗ W ⟶ Z) (i : ι) :
    Sigma.ι P i ▷ W ≫ descR P W f = f i := by
  rw [descR, BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
    Sigma.ι_desc, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

lemma descR_ext (W : PointedSSet.{0}) {Z : PointedSSet.{0}} {f g : (∐ P) ⊗ W ⟶ Z}
    (h : ∀ i, Sigma.ι P i ▷ W ≫ f = Sigma.ι P i ▷ W ≫ g) : f = g := by
  rw [← cancel_epi (β_ (∐ P) W).inv]
  apply tensor_sigma_hom_ext
  intro i
  rw [BraidedCategory.braiding_inv_naturality_right_assoc,
    BraidedCategory.braiding_inv_naturality_right_assoc, h i]

/-- Maps out of `X ⊗ ∐ Q` from their restrictions to the summands. -/
noncomputable def descL (X : PointedSSet.{0}) {Z : PointedSSet.{0}} (g : ∀ j, X ⊗ Q j ⟶ Z) :
    X ⊗ (∐ Q) ⟶ Z :=
  MonoidalClosed.uncurry (Sigma.desc fun j => MonoidalClosed.curry (g j))

@[reassoc]
lemma ι_descL (X : PointedSSet.{0}) {Z : PointedSSet.{0}} (g : ∀ j, X ⊗ Q j ⟶ Z) (j : κ) :
    X ◁ Sigma.ι Q j ≫ descL Q X g = g j := by
  rw [descL, ← MonoidalClosed.uncurry_natural_left, Sigma.ι_desc, MonoidalClosed.uncurry_curry]

/-- Maps out of `(∐ P) ⊗ (∐ Q)` from all summand pairs. -/
noncomputable def pairDesc {Z : PointedSSet.{0}} (f : ∀ i j, P i ⊗ Q j ⟶ Z) :
    (∐ P) ⊗ (∐ Q) ⟶ Z :=
  descR P (∐ Q) fun i => descL Q (P i) (f i)

@[reassoc]
lemma ι_pairDesc {Z : PointedSSet.{0}} (f : ∀ i j, P i ⊗ Q j ⟶ Z) (i : ι) (j : κ) :
    (Sigma.ι P i ⊗ₘ Sigma.ι Q j) ≫ pairDesc P Q f = f i j := by
  rw [tensorHom_def', Category.assoc, pairDesc, ι_descR, ι_descL]

lemma pair_ext {Z : PointedSSet.{0}} {f g : (∐ P) ⊗ (∐ Q) ⟶ Z}
    (h : ∀ i j, (Sigma.ι P i ⊗ₘ Sigma.ι Q j) ≫ f = (Sigma.ι P i ⊗ₘ Sigma.ι Q j) ≫ g) : f = g := by
  refine descR_ext P _ fun i => tensor_sigma_hom_ext _ _ fun j => ?_
  have := h i j
  rw [tensorHom_def', Category.assoc, Category.assoc] at this
  exact this

end pair

variable (a b : ℕ) (B K : PointedSSet.{0})

/-- The two free sequences. -/
noncomputable abbrev fX : SymmetricSequence.{0} := (seqFree a).obj B

/-- The two free sequences. -/
noncomputable abbrev fY : SymmetricSequence.{0} := (seqFree b).obj K

/-- The external product of the two free sequences. -/
noncomputable abbrev fXY : FiniteBijection × FiniteBijection ⥤ PointedSSet.{0} :=
  (fX a B).functor ⊠ (fY b K).functor

/-- The summand inclusion `B ∧ K ⟶ (fX ⊠ fY)(p)` at `(g, h)`. -/
noncomputable def ιp {p : FiniteBijection × FiniteBijection} (g : 𝔪 a ⟶ p.1) (h : 𝔪 b ⟶ p.2) :
    B ⊗ K ⟶ (fXY a b B K).obj p :=
  Sigma.ι (fun _ : 𝔪 a ⟶ p.1 => B) g ⊗ₘ Sigma.ι (fun _ : 𝔪 b ⟶ p.2 => K) h

/-- Descent out of `(fX ⊠ fY)(p)`. -/
noncomputable def descp {p : FiniteBijection × FiniteBijection} {Z : PointedSSet.{0}}
    (f : ∀ (_ : 𝔪 a ⟶ p.1) (_ : 𝔪 b ⟶ p.2), B ⊗ K ⟶ Z) : (fXY a b B K).obj p ⟶ Z :=
  pairDesc (fun _ : 𝔪 a ⟶ p.1 => B) (fun _ : 𝔪 b ⟶ p.2 => K) f

@[reassoc]
lemma ιp_descp {p : FiniteBijection × FiniteBijection} {Z : PointedSSet.{0}}
    (f : ∀ (_ : 𝔪 a ⟶ p.1) (_ : 𝔪 b ⟶ p.2), B ⊗ K ⟶ Z) (g : 𝔪 a ⟶ p.1) (h : 𝔪 b ⟶ p.2) :
    ιp a b B K g h ≫ descp a b B K f = f g h :=
  ι_pairDesc _ _ f g h

lemma descp_ext {p : FiniteBijection × FiniteBijection} {Z : PointedSSet.{0}}
    {f f' : (fXY a b B K).obj p ⟶ Z}
    (hf : ∀ g h, ιp a b B K g h ≫ f = ιp a b B K g h ≫ f') : f = f' :=
  pair_ext (fun _ : 𝔪 a ⟶ p.1 => B) (fun _ : 𝔪 b ⟶ p.2 => K) hf

@[reassoc]
lemma ιp_map {p p' : FiniteBijection × FiniteBijection} (u : p ⟶ p') (g : 𝔪 a ⟶ p.1)
    (h : 𝔪 b ⟶ p.2) :
    ιp a b B K g h ≫ (fXY a b B K).map u = ιp a b B K (g ≫ u.1) (h ≫ u.2) := by
  have e : (fXY a b B K).map u = seqMap a B u.1 ⊗ₘ seqMap b K u.2 := by
    rw [externalProductBifunctor_obj_map, ← tensorHom_def]
    rfl
  rw [e]
  exact (tensorHom_comp_tensorHom _ _ _ _).trans
    (congrArg₂ (· ⊗ₘ ·) (ι_seqMap a B g u.1) (ι_seqMap b K h u.2))

/-- The generator `B ∧ K ⟶ (fX ⊠ fY)(a, b)`. -/
noncomputable abbrev genPair : B ⊗ K ⟶ (fXY a b B K).obj (𝔪 a, 𝔪 b) :=
  ιp a b B K (p := (𝔪 a, 𝔪 b)) (𝟙 _) (𝟙 _)

/-- Two-variable Yoneda for the free sequences. -/
noncomputable def extYoneda (G : FiniteBijection × FiniteBijection ⥤ PointedSSet.{0}) :
    (fXY a b B K ⟶ G) ≃ (B ⊗ K ⟶ G.obj (𝔪 a, 𝔪 b)) where
  toFun α := genPair a b B K ≫ α.app (𝔪 a, 𝔪 b)
  invFun ψ :=
    { app p := descp a b B K (fun g h => ψ ≫ G.map ((g, h) : (𝔪 a, 𝔪 b) ⟶ p))
      naturality p p' u := by
        refine descp_ext a b B K fun g h => ?_
        rw [ιp_map_assoc, ιp_descp, ιp_descp_assoc, Category.assoc, ← G.map_comp]
        rfl }
  left_inv α := by
    ext p : 2
    refine descp_ext a b B K fun g h => ?_
    rw [ιp_descp, Category.assoc, ← α.naturality, ← Category.assoc, genPair, ιp_map]
    simp only [Category.id_comp]
  right_inv ψ := by
    change genPair a b B K ≫ descp a b B K _ = ψ
    rw [genPair, ιp_descp]
    exact (congrArg (ψ ≫ ·) (G.map_id (𝔪 a, 𝔪 b))).trans (Category.comp_id ψ)

/-- The Day universal property on Day functors. -/
noncomputable def dayHomEquiv (X Y H : SymmetricSequence.{0}) :
    (X ⊗ Y ⟶ H) ≃ (X.functor ⊠ Y.functor ⟶ tensor FiniteBijection ⋙ H.functor) where
  toFun φ := DayFunctor.η X Y ≫ Functor.whiskerLeft _ φ.natTrans
  invFun α := DayFunctor.tensorDesc α
  left_inv φ := DayFunctor.tensor_hom_ext fun x y => by
    simp only [DayFunctor.η_comp_tensorDesc_app]
    rfl
  right_inv α := DayFunctor.η_comp_tensorDec α

/-- Maps out of `seqFree a B ⊗ seqFree b K` are maps `B ∧ K ⟶ H_{a+b}`. -/
noncomputable def freeTensorHomEquiv (H : SymmetricSequence.{0}) :
    ((fX a B) ⊗ (fY b K) ⟶ H) ≃ (B ⊗ K ⟶ H.functor.obj (𝔪 a ⊗ 𝔪 b)) :=
  (dayHomEquiv _ _ H).trans (extYoneda a b B K _)

lemma freeTensorHomEquiv_comp {H H' : SymmetricSequence.{0}} (φ : (fX a B) ⊗ (fY b K) ⟶ H)
    (ψ : H ⟶ H') :
    freeTensorHomEquiv a b B K H' (φ ≫ ψ) =
      freeTensorHomEquiv a b B K H φ ≫ ψ.natTrans.app (𝔪 a ⊗ 𝔪 b) := by
  simp [freeTensorHomEquiv, dayHomEquiv, extYoneda]

end StableAdams.SectionedFibrationClassification.SymSp
