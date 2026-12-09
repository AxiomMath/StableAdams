module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.Tactic.Linter.Style
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of localizations and of polynomial rings

* `awayH f`: `AffPt (A_f) ≃ₜ {x | x f ≠ 0}`; `polyH n`: `AffPt ℂ[x₀, …, x_{n-1}] ≃ₜ ℂⁿ`;
* `awayPolyH g`: `AffPt (ℂ[x₀, …, x_{n-1}]_g) ≃ₜ {z ∈ ℂⁿ | g(z) ≠ 0}`.
-/

noncomputable section

open CategoryTheory MvPolynomial Set Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Points of a principal localization. -/
def awayH (f : A) : AffPt (Localization.Away f) ≃ₜ {x : AffPt A // x f ≠ 0} :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := fun y => ⟨restrictAway f y, restrictAway_ne_zero f y⟩
      invFun := fun x => extendAway f x.1 x.2
      left_inv := fun _ => restrictAway_injective f (restrictAway_extendAway f _ _)
      right_inv := fun x => Subtype.ext (restrictAway_extendAway f x.1 x.2) }
    (IsInducing.of_comp ((continuous_comap _).subtype_mk _) continuous_subtype_val
      (isOpenEmbedding_restrictAway f).1.isInducing)

/-- Points of affine space. -/
def polyH (n : ℕ) : AffPt (MvPolynomial (Fin n) ℂ) ≃ₜ (Fin n → ℂ) :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := coordMap (AlgHom.id ℂ _)
      invFun := fun z => aeval z
      left_inv := fun x => by
        apply MvPolynomial.algHom_ext; intro i; simp [coordMap]
      right_inv := fun z => by funext i; simp [coordMap] }
    (isOpenEmbedding_coordMap_id n).isInducing

/-- Points of a principal open of affine space. -/
def awayPolyH {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    AffPt (Localization.Away g) ≃ₜ {z : Fin n → ℂ // MvPolynomial.eval z g ≠ 0} :=
  (awayH g).trans ((polyH n).subtype fun x => by
    show x g ≠ 0 ↔ MvPolynomial.eval (coordMap (AlgHom.id ℂ _) x) g ≠ 0
    rw [← apply_q_eq_eval]; rfl)

variable {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℂ) (δ : MvPolynomial (Fin m) ℂ)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
