module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localized vertices of `L(A, W)`

For a relative category `(A, W)` and an object `a` of `A`, `lv W a` is the localized vertex `ℓ a`
of `L(A, W)`, the image of `a` under `ℓ : N A ⟶ L(A, W)`.
-/

open CategoryTheory Simplicial Opposite MorphismProperty

universe v w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable {A : Type (max w v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- The localized vertex of an object. -/
abbrev lv (a : A) : (LL W) _⦋0⦌ := (ell W).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve A) _⦋0⦌)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
