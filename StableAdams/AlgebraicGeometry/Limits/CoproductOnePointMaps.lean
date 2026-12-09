module

public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits

@[expose] public section

/-!
# Points of a coproduct of schemes from a one-point scheme

For a family of schemes `f : σ → Scheme` and a scheme `W` with exactly one point (e.g. `Spec` of a field):

* **`sigma_point_factor`**: every morphism `W ⟶ ∐ f` factors through one coproduct inclusion `Sigma.ι f i`
  (Mathlib's `sigmaMk`, `sigmaMk_mk`, `IsOpenImmersion.lift`);
* **`sigma_point_index_unique`**: the index is unique (Mathlib's `sigmaι_eq_iff`), and
  **`sigma_point_lift_unique`**: so is the factorization (`Sigma.ι` is a monomorphism).

These are the rank decompositions of points of the total object and arrow schemes `∐ Xⁿ_s`, `∐ Xⁿ_s ×_B Gₙ`
of a graded permutative category over `ℂ`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {σ : Type} (f : σ → Scheme.{0}) {W : Scheme.{0}}

/-- **A morphism from a one-point scheme into a coproduct factors through one inclusion.** -/
theorem sigma_point_factor (x : W ⟶ ∐ f) (a0 : W) (hW : ∀ a : W, a = a0) :
    ∃ i, ∃ y : W ⟶ f i, y ≫ Sigma.ι f i = x := by
  obtain ⟨⟨i, q⟩, hq⟩ := (sigmaMk f).surjective (x a0)
  refine ⟨i, IsOpenImmersion.lift (Sigma.ι f i) x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨b, rfl⟩
  refine ⟨q, ?_⟩
  rw [hW b, ← hq, sigmaMk_mk]

/-- **The index of the factorization is unique.** -/
theorem sigma_point_index_unique {i j : σ} (y : W ⟶ f i) (y' : W ⟶ f j)
    (h : y ≫ Sigma.ι f i = y' ≫ Sigma.ι f j) (a0 : W) : i = j := by
  have e : Sigma.ι f i (y a0) = Sigma.ι f j (y' a0) := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact congrArg Sigma.fst ((sigmaι_eq_iff f i j _ _).mp e)

/-- **The factorization is unique.** -/
theorem sigma_point_lift_unique {i : σ} (y y' : W ⟶ f i) (h : y ≫ Sigma.ι f i = y' ≫ Sigma.ι f i) : y = y' :=
  (cancel_mono (Sigma.ι f i)).mp h

end StableAdams.ArithmeticFractureSquare.Coherent
