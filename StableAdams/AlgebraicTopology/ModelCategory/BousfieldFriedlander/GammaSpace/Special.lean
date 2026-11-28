module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite powers of weak equivalences of simplicial sets

`powMap g n : Xⁿ → Yⁿ` and `isWeakEquivalence_powMap`: finite powers of a weak equivalence are
weak (no Kan hypothesis), from `simplicial_finite_products_preserve_weak_equivalences`
and `Xⁿ⁺¹ ≅ X × Xⁿ`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PtSSet

/-- `gⁿ : Xⁿ → Yⁿ`. -/
def powMap {X Y : SSet.{u}} (g : X ⟶ Y) (n : ℕ) : SSetPow X n ⟶ SSetPow Y n where
  app K := TypeCat.ofHom fun x i => g.app K (x i)
  naturality K L θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply g θ (x i)

lemma powMap_succ {X Y : SSet.{u}} (g : X ⟶ Y) (n : ℕ) :
    powMap g (n + 1) = (PowerRealization.powSuccIso X n).hom ≫ (g ⊗ₘ powMap g n) ≫ (PowerRealization.powSuccIso Y n).inv := by
  ext K x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

instance {X Y : SSet.{u}} (g : X ⟶ Y) : IsIso (powMap g 0) :=
  ⟨⟨{ app := fun K => TypeCat.ofHom fun _ i => i.elim0
      naturality := fun _ _ _ => by ext x; funext i; exact i.elim0 },
    by ext K x; funext i; exact i.elim0, by ext K x; funext i; exact i.elim0⟩⟩

/-- **Finite powers of a weak equivalence are weak.** -/
theorem isWeakEquivalence_powMap {X Y : SSet.{u}} (g : X ⟶ Y) (hg : SSetW.IsWeakEquivalence g)
    (n : ℕ) : SSetW.IsWeakEquivalence (powMap g n) := by
  induction n with
  | zero => exact SSetW.isWeakEquivalence_of_isIso _
  | succ n ih =>
    rw [powMap_succ]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp
      ((simplicial_finite_products_preserve_weak_equivalences.2.1 g (powMap g n) hg ih).comp
        (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.SectionedFibrationClassification.BFGamma
