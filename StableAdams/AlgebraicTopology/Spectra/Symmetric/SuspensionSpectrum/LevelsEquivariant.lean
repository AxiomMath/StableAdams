module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Σ_n`-equivariance of the generators of the free spectrum `F₀`

Model: the Tau Ceti
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (universe zero), `PointedSSet.{0}`.

`genZero_equivariant`: the generator `[c, a]` of `(F₀A)_n` is `Σ_n`-equivariant,
`σ · [c, a] = [σ · c, a]`, the permutation acting on `F₀A` by the module's functoriality and on
the sphere coordinate `c` by the symmetric sequence structure of the sphere.
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.FreeSpectrumGeneratorEquivariance.PontryaginThomDegree

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

/-! ### `Σ_n`-equivariance of the generators -/

/-- The generator `[c, a]` is `Σ_n`-equivariant: `σ · [c, a] = [σ · c, a]`. -/
theorem genZero_equivariant (n : ℕ) (A : PointedSSet.{0}) (σ : 𝔪 n ⟶ 𝔪 n) :
    genZero n A ≫ ((freeSpectrum 0).obj A).X.functor.map σ =
      (SymmetricSequence.sphere.functor.map σ ▷ A) ≫ genZero n A := by
  have h := freeLeg_balanced n 0 A σ (𝟙 _)
  rw [whiskerRight_zero] at h
  erw [Category.comp_id] at h
  refine Eq.trans ?_ h
  simp only [genZero, freeLeg, Category.assoc]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end StableAdams.SectionedFibrationClassification.FreeSpectrumGeneratorEquivariance.PontryaginThomDegree
