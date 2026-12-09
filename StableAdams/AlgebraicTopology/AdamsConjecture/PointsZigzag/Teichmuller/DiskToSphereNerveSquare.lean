module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conjugation of a commutative square by isomorphisms

`conj_square`: if maps `W₁`, `W₂` correspond to `z₁`, `z₂` under isomorphisms of their sources and
targets, a commutative square `z₁ ≫ t' = t ≫ z₂` gives the commutative square of `W₁`, `W₂` with the
conjugates of `t`, `t'`.
-/

open CategoryTheory CategoryTheory.Limits
 Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 40000000

/-- **Conjugation of a square by isomorphisms** (generic). -/
lemma conj_square {C : Type*} [Category C] {P₁ P₂ Q₁ Q₂ M₁ M₂ N₁ N₂ : C} (iF : P₁ ≅ M₁) (iC : P₂ ≅ M₂)
    (jF : Q₁ ≅ N₁) (jC : Q₂ ≅ N₂) {W₁ : P₁ ⟶ Q₁} {W₂ : P₂ ⟶ Q₂} {z₁ : M₁ ⟶ N₁} {z₂ : M₂ ⟶ N₂} {t : M₁ ⟶ M₂}
    {t' : N₁ ⟶ N₂} (h₁ : W₁ ≫ jF.hom = iF.hom ≫ z₁) (h₂ : W₂ ≫ jC.hom = iC.hom ≫ z₂) (h : z₁ ≫ t' = t ≫ z₂) :
    (iF.hom ≫ t ≫ iC.inv) ≫ W₂ = W₁ ≫ jF.hom ≫ t' ≫ jC.inv := by
  have h₂' : iC.inv ≫ W₂ = z₂ ≫ jC.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, h₂', ← Category.assoc t, ← h, Category.assoc, ← Category.assoc iF.hom,
    ← h₁, Category.assoc]

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

end StableAdams.ArithmeticFractureSquare.PointNerve
