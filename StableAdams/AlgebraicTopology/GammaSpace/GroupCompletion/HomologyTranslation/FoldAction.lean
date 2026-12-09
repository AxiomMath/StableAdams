module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.StableEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.DirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The translation clauses from graded data

Specializes `TranslationGlue` to the fold actions of a Γ-map `φ : A ⟶ B` at a vertex `v`, in every homology
degree, with integral (`ULift ℤ`) coefficients. The commutation hypothesis is `actH_natural`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.McDuffSegalGroupCompletion

variable {A B : GammaSpace.{1}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
  (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌)

/-- `H_q(φ)` intertwines the two fold actions. -/
theorem actH_comm (q : ℕ) :
    (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom ∘ₗ
        (actH (ULift.{1} ℤ) A hA v q).hom =
      (actH (ULift.{1} ℤ) B hB (imageVertex φ v) q).hom ∘ₗ
        (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom := by
  have h := congrArg ModuleCat.Hom.hom (actH_natural (ULift.{1} ℤ) hA hB φ v q)
  simpa only [ModuleCat.hom_comp] using h

/-- **Injective clause from kernel death**: in every degree, a class of `H_q(A(𝟏))` with vanishing image in
`H_q(B(𝟏))` is killed by a power of the source action. (`TranslationGlue.ker_killed_of_graded` derives this from a
grade splitting of the source, a component splitting of the target and per-grade kernel death.) -/
theorem translationInjective_of_ker
    (hK : ∀ q (z : ↥(SSet.homology (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) liftedIntegerCoefficient q)),
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom z = 0 →
      ∃ j : ℕ, ((actH (ULift.{1} ℤ) A hA v q).hom ^ j) z = 0) :
    translationInjective hA φ v := fun q x x' h =>
  TranslationGlue.exists_pow_eq_of_ker _ _ (hK q) x x' h

end StableAdams.McDuffSegalGroupCompletion
