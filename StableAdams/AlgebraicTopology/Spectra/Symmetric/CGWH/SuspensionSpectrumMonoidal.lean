module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrum
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Equivariance of the generator of the free spectrum `F₀`, native CGWH model

`genZero_equivariant`: the generator `[c, a]` of `(F₀A)_n ≅ C_t^{∧n} ∧ A` is
`Σ_n`-equivariant, `σ · [c, a] = [σ · c, a]`.
-/

universe u

open CategoryTheory MonoidalCategory Limits BraidedCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.FreeSpectrumGeneratorEquivariance.SequentialToSymmetricSmash

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.SectionedFibrationClassification.SymSp (freeModule freeModuleFunctor)
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

/-! ### `Σ_n`-equivariance of the level isomorphism -/

/-- The generator `[c, a]` is `Σ_n`-equivariant: `σ · [c, a] = [σ · c, a]`. -/
theorem genZero_equivariant (n : ℕ) (A : PtCGWH.{u}) (σ : 𝔪 n ⟶ 𝔪 n) :
    genZero n A ≫ ((freeSpectrum 0).obj A).X.functor.map σ =
      (sphereT.{u}.functor.map σ ▷ A) ≫ genZero n A := by
  have h := freeLeg_balanced n 0 A σ (𝟙 _)
  rw [whiskerRight_zero] at h
  erw [Category.comp_id] at h
  refine Eq.trans ?_ h
  simp only [genZero, freeLeg, Category.assoc]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end StableAdams.SectionedFibrationClassification.FreeSpectrumGeneratorEquivariance.SequentialToSymmetricSmash
