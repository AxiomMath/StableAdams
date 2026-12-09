module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.RealizedFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre square of the quotient map `E_A ⟶ Q`

For the retractive rigid quotient `q : E_A ⟶ Q = E_A ⊔_L B` and a base vertex `y`:

* `quotMap_proj` is the projection square and `zsec_quotMap` the section square;
* **`quotMap_fibre_square`**: the fibre square `incl_y ≫ q = inl ≫ quotIncl_y`: on strict fibres `q`
  is the collapse `Sing ∏_t V_t ⟶ QF = Sing ∏_t V_t / W` (the pushout `inl`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.ConnectiveComplexKTheory
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

theorem lift_whisker_inl :
    lift (𝟙 _) (SSet.const Untwist.v0) ≫ (tensorRight Δ[0]).map (pushout.inl (fibreW I A).ι (toPt0 I A)) =
      pushout.inl (fibreW I A).ι (toPt0 I A) ≫ lift (𝟙 _) (SSet.const Untwist.v0) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- **Fibre square**: on strict fibres the quotient map is the collapse `Sing ∏_t V_t ⟶ QF`. -/
theorem quotMap_fibre_square (y : BB I _⦋0⦌) :
    (rigidUntwist n I A).incl y ≫ quotMap I A = pushout.inl (fibreW I A).ι (toPt0 I A) ≫ quotIncl I A y := by
  show (lift (𝟙 _) (SSet.const Untwist.v0) ≫ (rigidUntwist n I A).triv y) ≫ quotMap I A =
    pushout.inl (fibreW I A).ι (toPt0 I A) ≫ lift (𝟙 _) (SSet.const Untwist.v0) ≫ quotTriv I A y
  rw [Category.assoc, ← quotTriv_inl, ← Category.assoc, lift_whisker_inl, Category.assoc]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
