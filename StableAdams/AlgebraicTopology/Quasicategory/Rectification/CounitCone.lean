module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CutChain
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The counit of comma rectification is an objectwise simplicial homotopy equivalence

At `b`, a simplex of `L_B R_B Y (b)` is `(σ, β)` with `σ` a relative-nerve simplex over `c : [n] → B` and
`β : c(n) → b`, and `ε_b(σ, β) = Y(β) y_{[n]}`. The cone `γ_k = β ∘ c(k → n)` is a natural map from `c` to the
constant chain at `b`; for a flag `t`, cutting along `γ` replaces `c(k)` by `b` where `t(k) = 1`, with labels pushed
forward along `γ`, and the new terminal arrow is `β` before the cut and the identity after it. This is a
simplicial homotopy from the identity to `s_b ε_b`, where the section `s_b(y)` is the constant string at `b` with
terminal arrow `1_b` and labels the restrictions of `y`; `ε_b s_b = 1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve CutChain

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u}) (b : B)

/-- The cone `γ_k = β ∘ c(k → n)` from a chain to the constant chain at `b`. -/
def cone {n : ℕ} (c : ComposableArrows B n) (β : c.obj (Fin.last n) ⟶ b) :
    c ⟶ (Functor.const (Fin (n + 1))).obj b where
  app k := c.map (homOfLE (Fin.le_last k)) ≫ β
  naturality k k' f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [← Category.assoc, ← c.map_comp]
    rfl

/-- The homotopy on `(σ, γ)` at a flag `t`, for any `γ : σ.b → b`. -/
noncomputable def hPγ {n : ℕ} (σ : Simp Y n) (γ : σ.b ⟶ (Functor.const (Fin (n + 1))).obj b) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    (LB (proj Y) b) _⦋n⦌ :=
  ofPair (proj Y) (hSimp σ γ t : RN Y _⦋n⦌) ((inr γ t).app (Fin.last n))

/-- Pairs agree when their simplices agree and their arrows agree up to transport. -/
lemma ofPair_eq_of {n : ℕ} {σ σ' : (RN Y) _⦋n⦌} (h : σ = σ') (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b)
    (β' : ((proj Y).app _ σ').obj (Fin.last n) ⟶ b)
    (hβ : β = eqToHom (by rw [h]) ≫ β') : ofPair (proj Y) σ β = ofPair (proj Y) σ' β' := by
  subst h
  rw [hβ, eqToHom_refl, Category.id_comp]

/-- **The homotopy is simplicial** (for a whiskered natural map). -/
lemma hPγ_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simp Y n) (γ : σ.b ⟶ (Functor.const (Fin (n + 1))).obj b)
    (t : ⦋n⦌ ⟶ ⦋1⦌) (γ' : (mapSimp Y θ σ).b ⟶ (Functor.const (Fin (m + 1))).obj b)
    (hγ : γ' = Functor.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor γ) :
    (LB (proj Y) b).map θ.op (hPγ Y b σ γ t) = hPγ Y b (mapSimp Y θ σ) γ' (θ ≫ t) := by
  subst hγ
  refine (map_ofPair (proj Y) θ _ _).trans ?_
  refine ofPair_eq_of Y b (hSimp_mapSimp σ γ t θ).symm _ _ ?_
  have hn := (inr γ t).naturality (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m))))
  simp only [Functor.const_obj_map] at hn
  refine Eq.trans ?_ (eqToHom_comp_self _ _).symm
  erw [eqToHom_comp_self]
  exact hn.trans (Category.comp_id _)

lemma cone_whisker {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simp Y n) (β : σ.b.obj (Fin.last n) ⟶ b)
    (β' : (mapSimp Y θ σ).b.obj (Fin.last m) ⟶ b)
    (hβ : β' = σ.b.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))) ≫ β) :
    cone b (mapSimp Y θ σ).b β' = Functor.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor (cone b σ.b β) := by
  subst hβ
  ext k
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) ((σ.b.map_comp _ _).symm.trans
    (congrArg σ.b.map (Subsingleton.elim _ _))))

end CommaRect

end StableAdams.SectionedFibrationClassification
